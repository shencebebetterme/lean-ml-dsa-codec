# ML-DSA wire formats in Lean 4

[![Verification](https://github.com/shencebebetterme/rustcrypto-ml-dsa-codec-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/rustcrypto-ml-dsa-codec-lean/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Source correspondence](docs/correspondence.md) · [FIPS 204, §7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf)

**What can a successful signature parse tell us about the original bytes?** For
ML-DSA-44, -65 and -87, the Lean model proves that encoding the returned fields
recovers **every input byte**, including unused hint slots. A second theorem
equates a block implementation using 128-bit words and residues modulo
8,380,417 with a signed, little-endian specification on *every* input, including
failures.

The implementation model follows [RustCrypto ml-dsa 0.1.3](https://docs.rs/ml-dsa/0.1.3/ml_dsa/)
and [module-lattice 0.2.6](https://docs.rs/module-lattice/0.2.6/module_lattice/).
A [Rust syntax translator](lift/src/main.rs) reads the original crates and
generates [the core packing expressions and signature norm guard](MlDsa/Source/Generated.lean).
Lean proves facts about the generated terms and handwritten control flow.
[Runtime comparisons](interop/src/main.rs) exercise the original APIs. The
claims concern wire formats. Signature validity, timing, code generation
and the security of ML-DSA are outside their scope.

## Start with the result

The two key statements, with type annotations omitted, are

```lean
Rust.decode s bs = (s.rustSignature.decode bs).map Rust.toFields

Rust.decode s bs = some fields → Rust.encode s fields = bs
```

Read [the exact statements and proofs](MlDsa/Rust.lean), then follow the small
lemmas below. The library uses the pinned Lean toolchain and a local copy of
the shared automation package.

| Question | Checked result |
| --- | --- |
| Does a parse accept exactly the canonical encodings of valid values? | [`Codec.exact`, `injective`, `rejects_iff`](MlDsa/Codec.lean) |
| Can an OR or shift silently lose a coefficient? | [`insert_exact`, `fill_exact`, `lowMask_eq`, `extract_exact`](MlDsa/Word.lean) |
| What crosses the boundary between blocks? | [`run_spec`, `pack_refines`, `unpack_refines`](MlDsa/Chunks.lean) for 3, 4, 6, 10, 13, 18 and 20 bits |
| Do the translated expressions compute the specified digits? | [`encodeBlock_exact`, `decodeBlock_exact`, `norm_iff`](MlDsa/Source/Refinement.lean) |
| What happens to unused bytes in the load buffer? | [`take_peel`, `fromLE_exact`, `zero_copy`](MlDsa/Source/Memory.lean) |
| Do block implementations agree with all four wire formats? | [`Implementation`](MlDsa/Implementation.lean) and [`public_decode`, `expanded_decode`, `w1_decode`](MlDsa/KeyFormats.lean) |
| Do field subtraction and maximum-norm checks fit in u32? | [`sub_val`, `norm_val`, `maxNorm_lt`](MlDsa/Scalar.lean) |
| How are negative coefficients and the infinity norm represented? | [`offset_exact`, `unoffset_exact`, `norm_exact`](MlDsa/Range.lean) |
| Can empty rows or zero padding create ambiguity? | [`parse_sound`, `parse_complete`](MlDsa/Hint.lean) and [`dense_canonical`](MlDsa/Dense.lean) |
| Does global preflight give the same result as consuming one row at a time? | [`slices_eq`, `writes_fit`, `decode_eq`, `encode_eq`](MlDsa/RustHint.lean) |
| Which checks does RustCrypto add to sigDecode? | [`rust_decode_iff`, `signature_exact`](MlDsa/Formats.lean) |

An all-zero string of the correct length illustrates the last distinction.
Its packed response decodes to γ₁, within Algorithm 27's range. RustCrypto
requires every absolute response coefficient to be **strictly below** γ₁ − β
at this API boundary. Both results are executable [regressions](tests/Smoke.lean).

| Parameter set | Public key | Expanded key | Signature | w₁ |
| --- | ---: | ---: | ---: | ---: |
| ML-DSA-44 | 1,312 | 2,560 | 2,420 | 768 |
| ML-DSA-65 | 1,952 | 4,032 | 3,309 | 768 |
| ML-DSA-87 | 2,592 | 4,896 | 4,627 | 1,024 |

Lengths in bytes are computed and checked by [`Level.lengths_checked`](MlDsa/Formats.lean).

## What connects the proof to Rust?

Start with the [generated `unpackStep`](MlDsa/Source/Generated.lean).
It shifts a u128 accumulator, truncates to u32, masks the result and
tests whether the width is 12. A [layout proof](MlDsa/Chunks.lean) rules
out that last branch for all seven ML-DSA widths. The same functions
run inside the executable signature and key models.

CI checks the archive digests, regenerates every selected expression
and runs six [source mutation tests](scripts/lift.py). Three are rejected
by the translator. Three produce valid Lean terms but fail the original
proofs at the expected declarations. A shared Lean command checks that each
failure leaves an unsolved goal. See the [correspondence map](docs/correspondence.md)
for the handwritten structures, assumptions and reproducible commands.

## Reproduce

Use Linux x86-64, Bash and elan with the pinned `lean-toolchain`. The Rust
comparison uses rustup with `rust-toolchain.toml`. The test harness needs Python ≥ 3.10. The full run also
fetches pinned ACVP data on first use. Run from the repository root.

```bash
lake build                   # all Lean proof modules
scripts/check.sh --lean      # smoke tests, axiom audit, kernel and Nanoda replay
scripts/check.sh             # regenerate the lifted terms and compare 60 records
scripts/check.sh --all       # proof mutation checks, ACVP and 633 differential records
```

The full run derives 75 public keys and 75 expanded keys from public NIST
test seeds, checks them against the expected bytes, constructs 75 w₁ vectors
from public coefficients, parses 360 ACVP signatures and exercises 48
hand-designed boundary cases. [The Rust emitter](interop/src/main.rs) returns
actual decoded coefficients. [The Lean checker](Compare.lean) compares those
coefficients, re-encoded bytes, accept/reject decisions and both Lean
implementations for every object type. An independent manifest checks every case identifier, object
type and expected outcome exactly once. [Negative controls](tests/negative.py)
exercise repeated or missing cases, altered fields and malformed test records.

[The audit](tests/Audit.lean) checks all library theorems, including private
helpers. The independent Rust checker [Nanoda](https://github.com/ammkrn/nanoda_lib)
checks the exported dependency closure of selected results with a three-axiom
[allowlist](tests/nanoda.json). See [the exact command](scripts/check.sh).

Only use the test harness with public test data. It prints decoded key material
and makes no attempt to erase buffers.

## Shared Lean tooling

[Word](MlDsa/Word.lean) uses `word_pack` for disjoint insertion and masked
reads, including the u32 shift and subtraction that build the mask.
[Scalar](MlDsa/Scalar.lean) uses `word_exact` to prove the unsigned offset
prevents underflow before field reduction. [Range](MlDsa/Range.lean) and [Dense](MlDsa/Dense.lean) use `map_step`
to prove inverse properties on reachable elements. The CI audit uses
`#crypto_audit` to include private and generated theorem declarations.

These are supplied by [lean-crypto-automation](https://github.com/shencebebetterme/lean-crypto-automation).
A [pinned source snapshot](vendor/lean-crypto-automation/UPSTREAM) is a local
Lake dependency, so a clean clone needs no credentials for another repository.
The check script verifies its SHA-256 manifest before building. Regenerate
it with the upstream `scripts/vendor.py` and review the diff when upgrading.
