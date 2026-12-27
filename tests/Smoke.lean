import MlDsa

open MlDsa

-- Independent, hand-sized examples of cross-byte layout and alignment.
#guard (Word.lowMask 13).toNat == 8191
#guard (Word.lowMask 20).toNat == 1048575
#guard Word.run Word.Width.d13.dec 1 (List.replicate 13 255) == List.replicate 8 8191
#guard Word.run Word.Width.d3.dec 1 [136, 198, 250] == [0, 1, 2, 3, 4, 5, 6, 7]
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

-- Generated little-endian reads, writes and norm guard.
#guard (Source.readBlock [0, 128, 254, 255] 4).toNat == 0xfffe8000
#guard Source.writeBlock 0xabcdef001234 4 == [0x34, 0x12, 0, 0xef]
#guard Source.encodeBlock 3 3 [0, 1, 2, 3, 4, 5, 6, 7] == [136, 198, 250]
#guard Source.decodeBlock 3 3 8 [136, 198, 250] == [0, 1, 2, 3, 4, 5, 6, 7]
#guard Source.rejectNorm [1, Field.q - 3] 3
#guard !Source.rejectNorm [1, Field.q - 3] 4

-- The all-zero wire has z = gamma1. FIPS sigDecode can parse it, while
-- RustCrypto checks the norm before returning the decoded signature.
#guard (Level.dsa44.signature.decode (List.replicate 2420 0)).isSome
#guard (Rust.decode .dsa44 (List.replicate 2420 0)).isNone

-- The unsigned comparison includes the center, with the next value reflected.
#guard Field.norm 4190208 == 4190208
#guard Field.norm 4190209 == 4190208
#guard Field.sub 4 (Field.q - 4) == 8
#guard Field.sub 4 8 == Field.q - 4
#guard Field.maxNorm [0, 3, Field.q - 5, 1] == 5

-- The checked interface rejects unused codes and truncated key fields.
#guard ((Rust.secretVector .dsa44 1).decode (7 :: List.replicate 95 0)).isNone
#guard ((Rust.secretVector .dsa65 1).decode (9 :: List.replicate 127 0)).isNone
#guard ((Rust.w1 .dsa44).decode (44 :: List.replicate 767 0)).isNone
#guard ((Rust.publicKey .dsa44).decode (List.replicate 1311 0)).isNone
#guard ((Rust.expandedKey .dsa44).decode (List.replicate 128 0 ++ [7] ++
  List.replicate (2560 - 129) 0)).isNone

-- Equal cuts with an empty middle row exercise global preflight and dense writes.
#guard RustHint.decode 3 4 [0, 255, 0, 0, 2, 2, 3] == some [[0, 255], [], [0]]
#guard RustHint.decode 3 4 [0, 255, 0, 1, 2, 2, 3] == none
#guard RustHint.decode 3 4 [0, 0, 0, 0, 2, 2, 3] == none
#guard RustHint.decode 3 4 [0, 1, 0, 0, 2, 1, 2] == none
#guard RustHint.decode 3 4 [0, 1, 0, 0, 2, 2, 5] == none
#guard RustHint.encode 4 [[0, 255], [], [0]] == [0, 255, 0, 0, 2, 2, 3]
