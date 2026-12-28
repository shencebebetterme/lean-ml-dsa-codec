# From source to statements

The left side of the equivalence theorems runs a combination of generated
operands, block expressions and handwritten loops. The pinned Rust
comparison executes the unmodified crates in [Cargo.lock](../interop/Cargo.lock).
The translator, correspondence of Rust types to Lean types, semantics of the
surrounding loops and crate APIs are reviewed assumptions. The proofs do not
cover general Rust semantics, borrowing, allocation, panics, constant-time
execution or compiler correctness.

| Source at published revision | Model and invariant |
| --- | --- |
| [module-lattice encoding.rs](https://github.com/RustCrypto/KEMs/blob/65955a2b65e1e212887a5c5b99ced39819bdccb2/module-lattice/src/encoding.rs) | [Word](../MlDsa/Word.lean) and [Chunks](../MlDsa/Chunks.lean) model the u128 accumulator, little-endian low bytes, zero-filled load and masked cast to u32. The special 12-bit reduction does not occur for these widths. |
| [ml-dsa encode.rs](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/encode.rs) | [Range](../MlDsa/Range.lean) proves the offset map on [−a,b], including negative field representatives. |
| [ml-dsa hint.rs](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/hint.rs) | [Hint](../MlDsa/Hint.lean) consumes cumulative cuts from left to right and requires strictly increasing rows. [Dense](../MlDsa/Dense.lean) relates each support to the scan of 256 flags. |
| [ml-dsa param.rs](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/param.rs) | [Formats](../MlDsa/Formats.lean) composes fixed-size products for Algorithms 22–28. |
| [Signature::decode](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/lib.rs#L103-L132) and [algebra.rs](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/algebra.rs) | [Rust](../MlDsa/Rust.lean) proves equivalence with the strict signed specification on all inputs. |

[Scalar](../MlDsa/Scalar.lean) models unsigned 32-bit subtraction, the
conditional reduction in [the field implementation](https://github.com/RustCrypto/KEMs/blob/65955a2b65e1e212887a5c5b99ced39819bdccb2/module-lattice/src/algebra.rs#L74-L77)
and the maximum of the response norms. A selection is modeled by its value.
The statement about a successful signature parse includes the strict norm
threshold. [Implementation](../MlDsa/Implementation.lean) composes refined
parsers, while [KeyFormats](../MlDsa/KeyFormats.lean) instantiates the
interface for both keys, w1 and the signature. Its checked range wrapper
represents an unused digit by an explicit failure. The Rust bit unpacker
asserts its input range for keys, so only well-formed keys are compared
at runtime.

## From Rust syntax to the checked definitions

[scripts/lift.py](../scripts/lift.py) uses Cargo's registry cache. It verifies
the SHA-256 digest of each original archive against a pinned value and the
oracle lockfile. It passes the selected unmodified files to a separate,
[locked Rust tool](../lift/Cargo.toml). No checkout of RustCrypto is needed.

| Input | Archive SHA-256 | Terms generated |
|---|---|---|
| [module-lattice 0.2.6](https://github.com/RustCrypto/KEMs/blob/65955a2b65e1e212887a5c5b99ced39819bdccb2/module-lattice/src/encoding.rs#L91-L144) | `fd2d44726fa99101900dbaee1ee3821fecffe3eac435ac75ffa18be3a538e8aa` | `start`, `packStep`, `writeBlock`, `mask`, `readBlock`, `unpackStep` |
| [ml-dsa 0.1.3](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/lib.rs#L115-L128) | `38e28827319205698f363692c269e81a627ed8a4817b0e2e94e26a062c39614f` | `rejectNorm` |

The same `ml-dsa` digest also covers
[`Hint::bit_unpack`](https://github.com/RustCrypto/signatures/blob/358f4a76d033b9e440d1e2caf3f916af009b4ea1/ml-dsa/src/hint.rs#L128-L161).
[The hint translator](../lift/src/hint.rs) checks the split, maximum,
short-circuit disjunction, window size, slice and loop shape, and the target
of the flag assignment. It emits the four comparison operators and the
Boolean written. Its fixed mapping uses list drop/take for the checked
slice shape and `Vector.setIfInBounds` for the write. These operations are
total in Lean. [The access lemmas](../MlDsa/HintAudit.lean) justify the
indices separately for all three sizes, even before row order is checked.
The handwritten outer loop constructs the error tags. Their order follows
the source, while the Rust API exposes only an optional result.

The tool parses with `syn`. [Wrapper checks](../lift/src/main.rs) require
the expected iterator, variable bindings, prefix copies, assignment targets
and rejection branch. [Expression translation](../lift/src/expr.rs) maps
supported operations recursively. It specializes `F::Int` to u32 and
the accumulator to u128. The field projection reads the unsigned component.
A call to `infinity_norm` is bound to the separate fold model in
[Scalar](../MlDsa/Scalar.lean). The compiler's type inference and name
resolution are outside this translation.

[Memory](../MlDsa/Source/Memory.lean) supplies the byte primitives.
A load copies exactly one block into the start of a zeroed 16-byte buffer.
A store peels 16 bytes by logical shifts and takes the required prefix.
[Refinement](../MlDsa/Source/Refinement.lean) supplies the two enumerations,
proves their arithmetic meaning and relates the generated comparison to
a strict bound. [Chunks](../MlDsa/Chunks.lean) proves the capacity and exact
input lengths and composes these operations across all blocks. The check
on width 12 survives translation. No ML-DSA width enters it, so this proof
does not establish any property of the ML-KEM 12-bit codec.

From the repository root, with the pinned Lean and Rust tools installed, run

```sh
lake build MlDsa +CryptoAutomation.Negative
python3 scripts/lift.py --check --proof-tests
```

Running `python3 scripts/lift.py` without flags refreshes
[Generated.lean](../MlDsa/Source/Generated.lean) and both upstream
[MIT notices](../third_party/). Changes must be reviewed before updating a
pin. The script expects the standard Cargo registry archive cache.

The mutation checks modify only disposable copies of the three source files.
They first compile an unchanged baseline, then check the translator or the
specified Lean theorem. For each supported edit, the script compiles the
new definitions and original proof prefix through that theorem. The shared
[`#crypto_reject` command](../vendor/lean-crypto-automation/CryptoAutomation/Negative.lean)
requires the selected unsolved-goal or failed-reflexivity diagnostic. It then discards the attempted
declaration. A timeout, compiler error or unexpectedly successful proof fails
the regression test. The unchanged baseline always includes all the proofs.

| Change in the temporary source | Expected result |
|---|---|
| Switch the accumulator update from OR to XOR | Reject the assignment |
| Copy a value-count prefix instead of a byte-count prefix | Reject the slice |
| Use a strict greater-than rejection guard | Reject the unsupported operator |
| Reverse the direction of the extraction shift | `unpackStep_eq` must fail |
| Move the 12-bit special case to 13 bits | `unpackStep_eq` must fail |
| Only reject when the norm equals the bound | `norm_iff` must fail |
| Increase the window size from 2 to 3 | Reject the window |
| Start a row slice at zero instead of its cut | Reject the slice |
| Exchange row and column in the flag assignment | Reject the assignment target |
| Require strictly increasing cuts | `cutOK_eq` must fail |
| Permit equal adjacent indices in a row | `rowOK_eq` must fail |
| Reject a cut equal to capacity | `tooLong_eq` must fail |
| Reject a zero padding maximum | `nonzero_eq` must fail |
| Clear the flag instead of setting it | `write_eq` must fail |

## Proof strategy

1. Represent a little-endian stream by a natural number and an explicit digit
   count. Equal capacities and a bound on every digit give a two-sided inverse.
2. Strengthen the machine-word invariant to an arbitrary occupied low prefix.
   The next coefficient fits above that prefix, so bitwise OR agrees with
   addition. The full width never exceeds 128. The reverse proof accounts for
   evaluating the right shift before the 32-bit cast. The mask is built by
   shifting a u32 one and subtracting one at that same width. A separate
   strict bound keeps this shift count below 32. Both extraction and
   insertion shifts on the u128 accumulator are below 128.
3. Reconstruct the value of a vector from smaller blocks by induction. The
   least common multiple of the coefficient width and eight fixes both strides.
   In the 13-bit case eight coefficients use 104 bits, the largest block here.
4. Decompose the signature as challenge bytes, response and hint. Prove that
   each parser consumes an exact length. The response uses the block theorem
   and unsigned modular subtractions. The [Rust-style hint decoder](../MlDsa/RustHint.lean)
   first checks the global maximum cut and the entire padding region. It then
   visits absolute slices, compares adjacent indices, and writes a 256-element
   vector of flags. The specification consumes prefixes and checks all pairs
   in a support. The proof relates their successes and failures, including
   repeated cuts. The fixed-size split into indices and cuts is shared.
5. The parser invariant retains an existential number of trailing zeros. The
   wire length then fixes this number uniquely. Flattening the rows alone
   would have lost empty rows, so the proof also reconstructs every cut.
6. Prove the Boolean result at each flag index after any prefix of writes.
   Every index written by a successful parse is within bounds. Scanning the
   dense row therefore reconstructs its sorted support. For encoding, a loop
   records the running position after every row and zero-fills the unused tail.
   Its two accumulators represent the two regions of Rust's output array.

## What the tests observe

[ACVP data](https://github.com/usnistgov/ACVP-Server/tree/3adf0837732eab0f801b387692b2db2166687208/gen-val/json-files)
is pinned by Git revision and four SHA-256 digests in [acvp.py](../scripts/acvp.py).
The compact fixture takes the first key pair and first signature per parameter
set. To reproduce it, run `python3 scripts/acvp.py | cmp - tests/acvp.txt`.

* The upstream public parameter traits expose decoded t₁, s₁, s₂, t₀, z and w₁.
  Each vector is flattened in polynomial order and compared as residues.
* RustCrypto keeps the Boolean hint array private. After a successful public
  signature parse, the harness checks re-encoding, splits the returned hint
  and compares support rows. The comparison cannot observe internal flags directly.
* Expanded private keys are public fixtures. The Lean decoder rejects unused
  digit codes. The deprecated upstream expanded-key API expects valid input,
  so only valid generated keys are compared for this format.
* The test scope ends at serialization. A parsable signature need not verify a
  message. The harness does not claim ACVP certification.

The separate [one-byte sweep](sweep.md) fixes a synthetic two-row hint
pattern. Its [512 surviving edits](../MlDsa/Neighborhood.lean) are proved
exhaustive for any valid prefix and checked against the Rust API for
one public prefix per level.

## Shared automation

[Word](../MlDsa/Word.lean) uses `word_pack` for disjoint insertion and masked
reads. [Scalar](../MlDsa/Scalar.lean) uses `word_exact` for subtraction
before field reduction. [Range](../MlDsa/Range.lean) and
[Dense](../MlDsa/Dense.lean) use `map_step` for inverse properties on
reachable elements. The [vendored source](../vendor/lean-crypto-automation/UPSTREAM)
is a local Lake dependency. CI checks its SHA-256 manifest before building.
Regenerate it with the shared library's `scripts/vendor.py` and review the
diff when upgrading.

## Replaying the proof independently

`scripts/check.sh --lean` builds the project, runs boundary examples, checks
transitive axiom dependencies, and asks `leanchecker` to replay each module.
It also exports 38 named theorems and their dependencies as JSON Lines.
[The replay driver](../vendor/lean-crypto-automation/scripts/replay.py)
checks that each requested name identifies a theorem record in the export,
then sends that file to Nanoda. The accepted axioms are propositional extensionality, classical choice
and quotient soundness. The byte streams and test outputs are never used as
axioms in these proofs.
