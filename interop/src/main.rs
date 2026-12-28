//! Emit actual RustCrypto field values alongside their wire representations.
//! Only public ACVP examples and synthetic boundary cases pass through this program.
#![forbid(unsafe_code)]

mod sweep;

use ml_dsa::{
    EncodedSignature, Keypair, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, Seed, Signature, SigningKey,
    VerifyingKey,
};
use module_lattice::{ArraySize, Field, Vector};
use std::fmt::{Display, Write};
use std::io::{self, BufRead};

fn unhex(input: &str) -> Vec<u8> {
    assert!(input.len().is_multiple_of(2));
    input
        .as_bytes()
        .chunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn csv(xs: &[impl Display]) -> String {
    let mut s = String::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        write!(s, "{x}").unwrap();
    }
    s
}

fn words<F: Field<Int = u32>, K: ArraySize>(xs: &Vector<F, K>) -> Vec<u32> {
    xs.0.iter()
        .flat_map(|poly| poly.0.iter().map(|x| x.0))
        .collect()
}

fn bytes(xs: &[u8]) -> Vec<u32> {
    xs.iter().copied().map(u32::from).collect()
}

fn emit(level: &str, label: &str, kind: &str, wire: &[u8], data: &[u32]) {
    println!("{level} {label} {kind} {} {}", csv(wire), csv(data));
}

// This is the expanded format being tested. Seed-based keys are the production API.
#[allow(deprecated)]
fn keys<P: MlDsaParams>(level: &str, id: &str, seed: &str, pk: &str, sk: &str) {
    let seed = Seed::try_from(unhex(seed).as_slice()).unwrap();
    let key = SigningKey::<P>::from_seed(&seed);
    let pk_bytes = key.verifying_key().encode();
    let sk_bytes = key.expanded_key().to_expanded();
    assert_eq!(pk_bytes.as_slice(), unhex(pk));
    assert_eq!(sk_bytes.as_slice(), unhex(sk));
    assert_eq!(VerifyingKey::<P>::decode(&pk_bytes).encode(), pk_bytes);

    let (rho, t1) = P::split_vk(&pk_bytes);
    let mut high = P::decode_t1(t1);
    let label = format!("keyGen-{id}");
    emit(
        level,
        &label,
        "pk",
        &pk_bytes,
        &[bytes(rho), words(&high)].concat(),
    );

    let (rho, k, tr, s1, s2, t0) = P::split_sk(&sk_bytes);
    let values = [
        bytes(rho),
        bytes(k),
        bytes(tr),
        words(&P::decode_s1(s1)),
        words(&P::decode_s2(s2)),
        words(&P::decode_t0(t0)),
    ]
    .concat();
    emit(level, &label, "sk", &sk_bytes, &values);

    // Generate legal w1 values from public coefficients, independent of signing.
    for poly in &mut high.0 {
        for x in &mut poly.0 {
            x.0 %= if level == "44" { 44 } else { 16 };
        }
    }
    let w = P::encode_w1(&high);
    assert_eq!(words(&P::decode_w1(&w)), words(&high));
    emit(level, &label, "w1", &w, &words(&high));
}

fn signature<P: MlDsaParams>(level: &str, label: &str, wire: &[u8], valid: bool) {
    let parsed = Signature::<P>::try_from(wire);
    assert_eq!(parsed.is_ok(), valid, "{level}/{label}");
    let Ok(sig) = parsed else {
        println!("{level} {label} sig {} reject", csv(wire));
        return;
    };
    let encoded = sig.encode();
    assert_eq!(encoded.as_slice(), wire);
    let (challenge, z, hint) = P::split_sig(&encoded);
    let mut fields = bytes(challenge);
    fields.extend(words(&P::decode_z(z)));
    // Private Hint is inaccessible. Use the public split after successful
    // decoding and re-encoding, and prefix each support with its length.
    let (indices, cuts) = P::split_hint(hint);
    let mut start = 0;
    for &end in cuts {
        fields.push(u32::from(end - start));
        fields.extend(bytes(&indices[usize::from(start)..usize::from(end)]));
        start = end;
    }
    emit(level, label, "sig", wire, &fields);
}

fn boundaries<P: MlDsaParams>(level: &str, original: &[u8]) {
    let encoded = EncodedSignature::<P>::try_from(original).unwrap();
    let (challenge, z, h) = P::split_sig(&encoded);
    let (indices, cuts) = P::split_hint(h);
    let cap = indices.len();
    let rows = cuts.len();
    let threshold = P::GAMMA1_MINUS_BETA;
    let q = 8_380_417;
    for (name, val, ok) in [
        ("positive-inside", threshold - 1, true),
        ("positive-equal", threshold, false),
        ("negative-inside", q - threshold + 1, true),
        ("negative-equal", q - threshold, false),
    ] {
        let mut response = P::decode_z(z);
        response.0[0].0[0].0 = val;
        let modified = P::concat_sig(challenge.clone(), P::encode_z(&response), h.clone());
        signature::<P>(level, name, &modified, ok);
    }
    let mut hint = h.clone();
    hint.fill(0);
    let check = |name, hint: &_, ok| {
        let modified = P::concat_sig(challenge.clone(), z.clone(), Clone::clone(hint));
        signature::<P>(level, name, &modified, ok);
    };
    check("empty", &hint, true);
    hint[0] = 1;
    check("padding", &hint, false);
    hint[0] = 0;
    hint[cap] = 1;
    check("decreasing-cuts", &hint, false);
    hint[cap..].fill(1);
    check("zero-index", &hint, true);
    hint[cap..].fill(2);
    check("repeated-index", &hint, false);
    hint[0] = 255;
    check("reversed-row", &hint, false);
    hint[0] = 0;
    hint[1] = 255;
    check("two-endpoints", &hint, true);
    hint[cap] = 1;
    hint[1] = 0;
    check("same-index-next-row", &hint, true);
    for (j, x) in hint[..cap].iter_mut().enumerate() {
        *x = u8::try_from(j).unwrap();
    }
    hint[cap..].fill(u8::try_from(cap).unwrap());
    check("full", &hint, true);
    hint[cap + rows - 1] += 1;
    check("oversized-cut", &hint, false);
    signature::<P>(level, "short", &original[..original.len() - 1], false);
    signature::<P>(level, "long", &[original, &[0]].concat(), false);
}

fn record<P: MlDsaParams>(tokens: &[&str], first: &mut bool) {
    match *tokens {
        ["keys", level, tc, seed, pk, sk] => keys::<P>(level, tc, seed, pk, sk),
        ["signature", level, tc, wire] => {
            let data = unhex(wire);
            signature::<P>(level, &format!("sigGen-{tc}"), &data, true);
            if *first {
                boundaries::<P>(level, &data);
                *first = false;
            }
        }
        _ => panic!("expected an ACVP key pair or signature"),
    }
}

fn main() {
    match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => {}
        [mode] if mode == "--sweep" => return sweep::run(),
        _ => panic!("usage: mldsa-oracle [--sweep]"),
    }
    let mut first = [true; 3];
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let tokens: Vec<_> = line.split_whitespace().collect();
        match tokens[1] {
            "44" => record::<MlDsa44>(&tokens, &mut first[0]),
            "65" => record::<MlDsa65>(&tokens, &mut first[1]),
            "87" => record::<MlDsa87>(&tokens, &mut first[2]),
            _ => panic!("unexpected ML-DSA parameter set"),
        }
    }
    assert!(!first.contains(&true), "missing signature coverage");
}
