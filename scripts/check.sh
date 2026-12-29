#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo "usage: $0 [--lean|--all|--transfer]" >&2; exit 2; fi
case "${1:-}" in
    --lean|--all|--transfer|"") ;;
    *) echo "usage: $0 [--lean|--all|--transfer]" >&2; exit 2 ;;
esac

(cd vendor/lean-crypto-tactics && sha256sum --quiet -c SHA256SUMS)
# This path uses only the checked-in public records and Python's standard library.
lake build MlDsa.Transfer
lake env leanchecker MlDsa.Transfer
python3 -S vendor/lean-crypto-tactics/scripts/replay.py MlDsa.Transfer tests/nanoda.json \
    MlDsa.Transfer.inspect_iff MlDsa.Transfer.sound MlDsa.Transfer.refused \
    MlDsa.Transfer.slice MlDsa.Transfer.byte_at MlDsa.Transfer.bytes_differ
python3 -S tests/test_transfer.py
if [[ ${1:-} == --transfer ]]; then exit 0; fi

lake build MlDsa +CryptoAutomation.Audit +CryptoAutomation.Negative
lake env lean -DwarningAsError=true tests/Smoke.lean
lake env lean -DwarningAsError=true tests/HintDemo.lean
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker MlDsa
python3 vendor/lean-crypto-tactics/scripts/replay.py MlDsa tests/nanoda.json \
    MlDsa.Source.Memory.zero_copy MlDsa.Source.Memory.take_peel MlDsa.Source.packLoop_eq \
    MlDsa.Source.encodeBlock_exact MlDsa.Source.decodeBlock_exact MlDsa.Source.norm_iff \
    MlDsa.Word.Layout.block_eq MlDsa.Word.lowMask_eq MlDsa.Word.Layout.shift_safe MlDsa.Word.Layout.extract_shift_safe \
    MlDsa.Rust.encode_exact MlDsa.Rust.decode_exact \
    MlDsa.Rust.canonical MlDsa.Rust.roundtrip \
    MlDsa.Rust.expanded_decode MlDsa.Rust.expanded_canonical \
    MlDsa.Rust.public_decode MlDsa.Rust.w1_decode MlDsa.Field.maxNorm_lt \
    MlDsa.Implementation.roundtrip MlDsa.Implementation.represent_injective \
    MlDsa.Implementation.rejects_iff MlDsa.Level.signature_exact MlDsa.Level.lengths_checked \
    MlDsa.RustHint.decode_eq MlDsa.RustHint.encode_eq MlDsa.RustHint.writes_fit \
    MlDsa.RustHint.access_bounds MlDsa.RustHint.first_bad_iff MlDsa.RustHint.rejects_iff \
    MlDsa.Rust.hint_suffix MlDsa.Neighborhood.exact_edits MlDsa.Neighborhood.count \
    MlDsa.Neighborhood.signature_edits \
    MlDsa.Hint.mark_scan MlDsa.Hint.dense_canonical \
    MlDsa.Codec.injective MlDsa.Codec.rejects_iff

python3 tests/signature.py
if [[ ${1:-} == --lean ]]; then exit 0; fi
cargo fmt --manifest-path lift/Cargo.toml --check
cargo clippy --locked --manifest-path lift/Cargo.toml --all-targets -- -D warnings
cargo test --locked --manifest-path lift/Cargo.toml
if [[ ${1:-} == --all ]]; then
    python3 scripts/lift.py --check --proof-tests
else
    python3 scripts/lift.py --check
fi
lake build compare sweep
cargo fmt --manifest-path interop/Cargo.toml --check
cargo clippy --locked --manifest-path interop/Cargo.toml -- -D warnings
cargo build --locked --release --manifest-path interop/Cargo.toml
oracle=interop/target/release/mldsa-oracle
if [[ ${1:-} == --all ]]; then
    python3 -m unittest discover -s tests -p test_acvp.py
    python3 scripts/acvp.py | cmp - tests/acvp.txt
    python3 scripts/acvp.py --all | "$oracle" | .lake/build/bin/compare --all
else
    "$oracle" < tests/acvp.txt | .lake/build/bin/compare
fi
python3 tests/negative.py
python3 scripts/sweep.py
