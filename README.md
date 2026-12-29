# Lean ML-DSA Codec

[![Verification](https://github.com/shencebebetterme/lean-ml-dsa-codec/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/lean-ml-dsa-codec/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Read the proof](MlDsa/Rust.lean) · [Rust correspondence](docs/correspondence.md) · [FIPS 204 §7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

This Lean 4 library verifies the byte format of ML-DSA signatures. For the
ML-DSA-44, -65 and -87 signature models, Lean proves that every successful
parse re-encodes to the **exact input**. Even the padding is determined.
The proof connects 128-bit packing, modular arithmetic and a dense hint
array to an independent signed, little-endian specification.

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-ml-dsa-codec)

## What the proof covers

| Reviewer question | Where to look |
| --- | --- |
| Does the model accept and reject exactly the right bytes? | [`Rust.decode_exact`, `canonical`, `roundtrip`](MlDsa/Rust.lean) cover arbitrary inputs. [`signature_exact`](MlDsa/Formats.lean) spells out the field conditions. |
| What comes from real Rust source? | A [syntax translator](lift/src/main.rs) reads three files from two pinned crates. It emits [Lean terms](MlDsa/Source/Generated.lean) for packing, load/store, the norm guard and [hint checks and writes](lift/src/hint.rs). |
| Why do the two hint parsers agree? | [One](MlDsa/Hint.lean) consumes prefixes and checks every pair. [The other](MlDsa/RustHint.lean) checks global cuts, compares neighbors and sets dense flags. [`access_bounds`](MlDsa/HintAudit.lean) covers slices and write indices even on paths with a later rejection. |
| Can a shift, mask or cast lose a coefficient? | [Word lemmas](MlDsa/Word.lean), [buffer refinement](MlDsa/Source/Memory.lean) and [block composition](MlDsa/Chunks.lean) handle widths 3, 4, 6, 10, 13, 18 and 20. |
| How do signed values enter the unsigned implementation? | [32-bit subtraction and norm](MlDsa/Scalar.lean), [signed offsets](MlDsa/Range.lean) and [key formats](MlDsa/KeyFormats.lean) use the same [refinement interface](MlDsa/Implementation.lean). |

One API detail matters. An all-zero string of the correct length passes
the format checks of FIPS 204 Algorithm 27. [RustCrypto `ml-dsa 0.1.3`](https://docs.rs/ml-dsa/0.1.3/ml_dsa/)
also requires the absolute response coefficients to be strictly below γ₁ − β.
The [executable regression](tests/Smoke.lean) checks both outcomes.

| Wire length in bytes | Public key | Expanded key | Signature | w₁ |
| --- | ---: | ---: | ---: | ---: |
| ML-DSA-44 | 1,312 | 2,560 | 2,420 | 768 |
| ML-DSA-65 | 1,952 | 4,032 | 3,309 | 768 |
| ML-DSA-87 | 2,592 | 4,896 | 4,627 | 1,024 |

The sizes are [checked in Lean](MlDsa/Formats.lean). The expanded key is the
raw expanded format, distinct from the public 32-byte seed API.

## Two sevens, one changed byte

An ML-DSA-44 hint ends with four cumulative counts called cuts. Keep the 80
index bytes fixed at `07 07` followed by 78 zeros. Change one cut.

| Cuts in hex | Rows seen by the parser | Result |
| --- | --- | --- |
| `01 02 02 02` | `[7] [7] [] []` | Accept the baseline |
| **`02`** `02 02 02` | `[7,7] [] [] []` | Reject a duplicate in row 0 |
| `01` **`01`** `02 02` | `[7] [] [7] []` | Accept an empty second row |
| `01 02 02` **`03`** | `[7] [7] [] [0]` | Accept a zero that used to be padding |

**Exactly 512 one-byte edits are accepted per parameter set** for this
two-singleton fixture and any prefix that passes the modeled challenge and
response checks. Each of the two sevens has 255 alternatives. Only the last
two kinds of cut edits above survive. Lean proves the
[complete list, its length and absence of duplicates](MlDsa/Neighborhood.lean).
The [RustCrypto comparison](docs/sweep.md) checks **all 58,140 edits** across
three public prefixes, including every rejection. Acceptance here means a
successful parse. Verifying a signature against a message is a separate operation.

Try the four examples with the pinned Lean toolchain and no Rust dependencies.

```sh
lake build
lake env lean tests/HintDemo.lean
```

## Check a public signature record

The [three examples](examples) are signature lines from the pinned ACVP
preview. The [CLI](scripts/signature.py) accepts a single line of the form
`signature LEVEL TEST_ID HEX`, with level 44, 65 or 87 and 1 to 4,628 bytes.

```sh
lake build
out=$(mktemp -d)
python3 scripts/signature.py examples/signature44.txt --write "$out/Codec.lean"
python3 scripts/signature.py examples/signature44.txt --verify "$out/Codec.lean"
python3 scripts/signature.py examples/truncated.txt  # exit 1
```

The Lean evaluator picks a verdict. Kernel reduction independently proves
it for every supplied byte. Success (0) also proves exact re-encoding.
Rejection (1) proves absence of an encoding in the modeled RustCrypto
domain. Errors (2) include invalid record syntax, I/O, proof mismatch and
tool failure. A one-byte truncation exercises rejection.

Verification compares the proof against fresh output including the SHA-256
of the entire record and runs only regenerated Lean code. The wrapper and
hex decoding are trusted. The test ID is a label. A successful parse does
not authenticate the signature or establish ACVP provenance. Use public
fixtures only, as the certificate includes the bytes.


## Reproduce the evidence

On Linux x86-64 use Bash, elan, rustup and Python 3.10+. The toolchain files
pin Lean and Rust. The full run fetches pinned NIST ACVP data on first use.

```sh
scripts/check.sh --lean    # proofs, examples, axiom audit, leanchecker and Nanoda
scripts/check.sh           # add source regeneration, 60 records and the hint sweep
scripts/check.sh --all     # all 633 records, 14 source edits and the same sweep
```

* **Proof replay.** [The audit](tests/Audit.lean) visits the library's
  transitive dependencies. [The export check](vendor/lean-crypto-tactics/scripts/replay.py)
  requires every named theorem to be present before
  [Nanoda](https://github.com/ammkrn/nanoda_lib) rechecks the exported closure
  under a [three-axiom allowlist](tests/nanoda.json).
* **Source correspondence.** CI verifies crate digests and regenerates the
  checked terms. Of [14 temporary Rust edits](scripts/lift.py), six violate
  the supported syntax and eight translate but break a designated proof.
* **Interoperability.** [Unmodified RustCrypto](interop/src/main.rs) and
  [both Lean models](Compare.lean) compare 75 public keys, 75 expanded keys,
  75 derived w₁ vectors, 360 ACVP signatures and 48 boundary cases. A separate
  [manifest and negative controls](tests/negative.py) catch missing and
  mislabeled samples. Use public fixtures only. The harness prints key material.

## Trust boundary

The theorems cover generated Lean expressions and handwritten models of
control flow, fields and memory. The source translator, type correspondence
and compiler are outside the proof. The project makes no claim about
signature validity, side channels or scheme security.
[Source map and assumptions](docs/correspondence.md) ·
[Shared proof tools](https://github.com/shencebebetterme/lean-crypto-tactics) ·
[Vendored revision](vendor/lean-crypto-tactics/UPSTREAM)
