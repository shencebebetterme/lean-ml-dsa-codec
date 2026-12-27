import MlDsa

open MlDsa

-- Independent, hand-sized examples of cross-byte layout and alignment.
#guard (Radix.packed 1 3).encode [0, 1, 2, 3, 4, 5, 6, 7] == [136, 198, 250]
#guard (Radix.packed 1 3).decode [136, 198, 250] == some [0, 1, 2, 3, 4, 5, 6, 7]
#guard Word.run Word.Width.d3.enc 1 [0, 1, 2, 3, 4, 5, 6, 7] == [136, 198, 250]
#guard (Radix.packed 1 3).decode [256, 0, 0] == none
#guard (Radix.packed 1 3).decode [1, 2, 3, 4] == none
#guard (Level.dsa44.secretVector 1).decode (7 :: List.replicate 95 0) == none
#guard (Level.dsa65.secretVector 1).decode (9 :: List.replicate 127 0) == none

private def small := Hint.codec 3 4 (by decide)
#guard small.decode [0, 255, 0, 0, 2, 2, 3] == some [[0, 255], [], [0]]
#guard small.decode [0, 255, 0, 1, 2, 2, 3] == none
#guard small.decode [0, 0, 0, 0, 2, 2, 3] == none
#guard small.decode [0, 1, 0, 0, 2, 1, 2] == none
#guard small.decode [0, 1, 0, 0, 2, 2, 5] == none

-- The all-zero wire has z = gamma1. FIPS sigDecode can parse it, while
-- RustCrypto checks the norm before returning the decoded signature.
#guard (Level.dsa44.signature.decode (List.replicate 2420 0)).isSome
#guard (Rust.decode .dsa44 (List.replicate 2420 0)).isNone
