# Lean ML-DSA Codec

Check the byte layout of ML-DSA signatures. Lean proves that every successful parse in the model re-encodes to the original bytes.

[中文导读](docs/zh.md) · [Check one record](#check-a-public-signature-record) · [Rust correspondence](docs/correspondence.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **All 10,356 bytes arrived. SQLite put offset 1024 before 512.**

A CSV import left the fragment offsets in a `TEXT` column. Use Lean to check reassembly first,
then [check the ML-DSA codec](#check-a-public-signature-record) for byte-for-byte recovery.

## Reassemble public records from CSV and SQLite

With Lean 4.35.0, Lake and Python 3.10+ installed, run the [checker](scripts/transfer.py) offline
from the repository root. The [stored records](examples/transfer) require no database, Rust build or extra Python packages.

```sh
lake build MlDsa.Transfer
python3 -S scripts/transfer.py examples/transfer/ordered.json

# Counterexample, expected exit 1
python3 -S scripts/transfer.py examples/transfer/lexical.json
```

The [recorder](scripts/capture_transfer.py) splits [three public records](examples)
into 22 fragments of up to 512 bytes, writes CSV and imports it into SQLite.
Both queries return the same total length. Only the ordering expression changes.

| Query and capture | Offsets in the first row | `bytesMatch` | Exit |
| --- | --- | --- | ---: |
| [`ORDER BY seq, CAST(base AS INTEGER)`](examples/transfer/ordered.json) | 0, 512, 1024, 1536, 2048 | `true` | 0 |
| [`ORDER BY seq, base`](examples/transfer/lexical.json) | 0, 1024, 1536, 2048, 512 | `false` | 1 |

The JSON reports `badOffset` at **the second fragment of the first row** (`row=0`, `part=1`),
with `expected=512` and `actual=1024`. Keep the row order and sort the offsets numerically
within each row. The [Lean checker](MlDsa/Transfer.lean) reads fragments in the order supplied.

An [alternate capture](examples/transfer/alternate.json) reverses the requested file order
and uses 997-byte chunks. All three records reassemble correctly from 12 fragments.

### Recapture and compare the files

The capture used CPython 3.13.2 with SQLite 3.47.1. This optional step uses Python’s
`sqlite3` module to reproduce the queries. The comparison checks the restored text
against the original files, and the loop verifies the refusal certificate.

```sh
lake build MlDsa.Transfer
out=$(mktemp -d)
python3 -S scripts/capture_transfer.py "$out/fresh"
for name in ordered alternate lexical; do
  cmp "examples/transfer/$name.json" "$out/fresh/$name.json" || exit 1
done
python3 -S scripts/transfer.py "$out/fresh/ordered.json" --write "$out/Transfer.lean"
python3 -S scripts/transfer.py examples/transfer/ordered.json --verify "$out/Transfer.lean"
python3 -S scripts/transfer.py examples/transfer/ordered.json --restore "$out/received.txt"
cat examples/signature44.txt examples/signature65.txt examples/signature87.txt | cmp - "$out/received.txt"
for mode in --write --verify; do
  status=0
  python3 -S scripts/transfer.py examples/transfer/lexical.json "$mode" "$out/Refused.lean" || status=$?
  test "$status" -eq 1 || exit 1
done
```

### What the transfer proof guarantees

[Lean proves the check equivalent to lossless transfer](MlDsa/Transfer.lean).
`Transfer.sound` recovers every original label and byte in order and requires
unique labels, nonempty fragments and contiguous offsets. `Transfer.slice`
locates any fragment in its original row. `Transfer.byte_at` proves that
each original byte belongs to exactly one fragment position and gives the
corresponding local read. The checker compares little-endian
words **and widths**, so dropping a trailing zero is observable. In the text
sort case the kernel proves both the first offset error and unequal payloads.
An [independent test](tests/TransferEdit.lean.in) changes only the first
group’s test ID. Lean proves that all counts and payloads agree and that the mismatched
label violates the transfer contract.

* **The input** is a UTF-8 JSON object with exactly three fields. It has `format` set to
  `public-transfer-v1`, `source` containing rows and `stream` containing
  one array of fragments per row in observed order. A row has `level`
  (44, 65 or 87), positive `testId` and `hex` with complete byte pairs.
  A fragment adds a zero-based byte `offset`. Integers use at most nine
  decimal digits. The limits are 128 KiB of JSON, 16 rows and 16 KiB of
  decoded bytes per side, and 128 fragments in total.
* **Exit code 0** means accepted, 1 means a proven transfer fault and
  2 covers malformed input, I/O, tool failure or certificate mismatch.
  `--write` and `--verify` report the same JSON and status for a given
  capture, including a refusal. `--restore` writes signature lines using
  uppercase hex from accepted fragments only. Output paths must be new.
* **The certificate** binds the entire JSON file by SHA-256 and
  includes the typed data. Verification compares bytes before running only
  regenerated code with `lean --trust=0`. Trust the capture, JSON and hex
  conversion, proof emitter and text writer. This path treats payloads as
  opaque public bytes. It does not validate signature syntax, provenance,
  authenticity or the SQLite implementation.

## What the proof covers

This Lean 4 library verifies the byte format of ML-DSA signatures. For the
ML-DSA-44, -65 and -87 signature models, Lean proves that every successful
parse re-encodes to the **exact input**. Even the padding is determined.
The proof connects 128-bit packing, modular arithmetic and a dense hint
array to an independent signed, little-endian specification.

[Read the codec proof](MlDsa/Rust.lean) · [FIPS 204 §7](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf)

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

[Manual verification workflow](https://github.com/shencebebetterme/lean-ml-dsa-codec/actions/workflows/ci.yml)

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-ml-dsa-codec)

On Linux x86-64 use Bash, elan, rustup and Python 3.10+. The toolchain files
pin Lean and Rust. The full run fetches pinned NIST ACVP data on first use.

```sh
scripts/check.sh --transfer  # offline SQLite recapture, Lean proofs and CLI checks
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
