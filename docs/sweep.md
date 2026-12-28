# Which of 58,140 one-byte edits will parse?

For each parameter set start with the two singleton rows `[7] [7]` and
make every remaining row empty. A hint concatenates an index array with a
cut array. For ML-DSA-44 the index bytes are `07 07` and 78 zeros. The
four cuts are `01 02 02 02`. Positions start at zero.

## Predict the answer before running Rust

Write `ω` for the index capacity and `k` for the number of rows.

| Position | New value | Why this works | Number |
| --- | --- | --- | ---: |
| 0 | Any byte other than 7 | The first row is a singleton. | 255 |
| 1 | Any byte other than 7 | The second row is also a singleton. | 255 |
| ω + 1 | 1 | The second row becomes empty. The next row receives its seven. | 1 |
| ω + k − 1 | 3 | A single zero moves out of padding and into the last row. | 1 |

Why only these? The first cut can place both sevens in the same row,
which fails strict order. Any change to a padding byte leaves a nonzero
tail. Interior cuts are pinned between their two neighbors, except for
the second cut. Increasing the final cut by two or more either consumes
repeated zeros or exceeds capacity.

[`Neighborhood.signature_edits`](../MlDsa/Neighborhood.lean) proves both
directions for **any** challenge and decoded response satisfying the length,
byte and norm conditions. It uses [`Rust.hint_suffix`](../MlDsa/HintAudit.lean)
to isolate the suffix, [`RustHint.unpack_eq`](../MlDsa/RustHint.lean) to switch
to a consuming parser, and induction on the number of remaining empty rows.
`Neighborhood.count` proves that the explicit list has 512 elements with
no repeated position/value pairs. `exact_edits` excludes unchanged or invalid
positions and values. The proof does not read the measured counts.

## Compare to the original API

[The Rust program](../interop/src/sweep.rs) keeps the challenge and response
of public ACVP sigGen cases 1, 31 and 61. It replaces the hint with the
fixture and calls `Signature::try_from` on the full wire for **all 256**
values at each position. It checks byte-for-byte re-encoding on every
success. The unchanged byte is a control at each position and is excluded
from the totals. Thus the count is `(84 + 61 + 83) × 255`.

[The Lean checker](../Sweep.lean) validates the prefix, reruns the full
model on the baseline and its duplicate-index edit, then compares both
hint decoders, the Rust decision and the predicted list. It also checks
canonical bytes on success. [The driver](../scripts/sweep.py) binds every
prefix to the committed ACVP sample, checks the [recorded counts](sweep.txt)
and exercises eight controls including both directions of decision mismatch.

| Set | Changed inputs | Accepted | Decreasing cuts | Past capacity | Nonzero padding | Row order |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 44 | 21,420 | 512 | 764 | 175 | 19,890 | 79 |
| 65 | 15,555 | 512 | 1,274 | 200 | 13,515 | 54 |
| 87 | 21,165 | 512 | 1,784 | 180 | 18,615 | 74 |

Only the accept/reject bit comes from RustCrypto. The four rejection
columns report the **first** failed check in the Lean model. The
[access proof](../MlDsa/HintAudit.lean) checks the preconditions of the
maximum, padding slice, row slices and dense writes independently of
successful decoding. `first_bad_iff` identifies the first bad row using
all-pairs order even though the implementation checks only neighbors.

## Reproduce

```sh
lake build sweep
cargo build --locked --release --manifest-path interop/Cargo.toml
python3 scripts/sweep.py
```

For a shorter Lean-only walkthrough, run `lake build` followed by
`lake env lean tests/HintDemo.lean`. See [the source map](correspondence.md)
for the scope of the Rust-to-Lean translation. This experiment concerns
wire syntax. None of the edited inputs is asserted to verify a message.
