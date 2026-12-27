# From source to statements

The implementation boundary is a manually written Lean model. A full proof
of Rust semantics, panics, allocator behavior, constant-time execution or
compiler correctness would require additional work. The pinned Rust comparison
executes the unmodified crates in [Cargo.lock](../interop/Cargo.lock).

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

## Replaying the proof independently

`scripts/check.sh --lean` builds the project, runs boundary examples, checks
transitive axiom dependencies, and asks `leanchecker` to replay each module.
It also exports a selected theorem closure as JSON Lines and streams it to
Nanoda. The accepted axioms are propositional extensionality, classical choice
and quotient soundness. The byte streams and test outputs are never used as
axioms in these proofs.
