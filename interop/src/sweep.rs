//! Sweep a single byte of a synthetic hint while preserving a real ACVP
//! challenge and response. This tests the wire parser only.
use crate::{csv, unhex};
use ml_dsa::{EncodedSignature, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, Signature};
use std::io::{self, BufRead};

fn sweep<P: MlDsaParams>(level: &str, original: &[u8]) {
    let encoded = EncodedSignature::<P>::try_from(original).unwrap();
    let (challenge, z, h) = P::split_sig(&encoded);
    let cap = P::split_hint(h).0.len();
    let mut hint = h.clone();
    hint.fill(0);
    hint[..2].fill(7);
    hint[cap..].fill(2);
    hint[cap] = 1;
    let offset = challenge.len() + z.len();
    let mut wire = P::concat_sig(challenge.clone(), z.clone(), hint.clone());
    println!(
        "{level} prefix {} {} {}",
        csv(challenge),
        csv(z),
        csv(&hint)
    );
    for (position, &saved) in hint.iter().enumerate() {
        let mut decisions = String::with_capacity(256);
        for replacement in 0..=u8::MAX {
            wire[offset + position] = replacement;
            match Signature::<P>::try_from(wire.as_slice()) {
                Ok(sig) => {
                    assert_eq!(sig.encode(), wire);
                    decisions.push('1');
                }
                Err(_) => decisions.push('0'),
            }
        }
        wire[offset + position] = saved;
        println!("{level} {position} {decisions}");
    }
}

pub(super) fn run() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let tokens: Vec<_> = line.split_whitespace().collect();
        match tokens[..] {
            ["keys", ..] => {}
            ["signature", level, _, wire] => {
                let data = unhex(wire);
                match level {
                    "44" => sweep::<MlDsa44>(level, &data),
                    "65" => sweep::<MlDsa65>(level, &data),
                    "87" => sweep::<MlDsa87>(level, &data),
                    _ => panic!("unexpected ML-DSA parameter set"),
                }
            }
            _ => panic!("expected an ACVP key pair or signature"),
        }
    }
}
