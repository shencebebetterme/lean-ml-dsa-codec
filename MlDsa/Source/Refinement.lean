import MlDsa.Source.Generated

/-!
Connect the generated expressions to the independent word model. The two
recursive traversals are the value semantics of Rust's enumerate calls.
Chunking, vector shape and valid widths are handled in MlDsa.Chunks.
-/
namespace MlDsa.Source
open Word Radix

theorem packStep_eq (d j : Nat) (acc : U128) {x : Nat} (hx : x < 2^32) :
    packStep d j acc (Field.word x) = Word.insert acc (d*j) x := by
  have e : (Field.word x).setWidth 128 = BitVec.ofNat 128 x := by
    have wide : x < 2^128 := by omega
    unfold Field.word
    apply BitVec.eq_of_toNat_eq
    word_exact
  simp only [packStep, e, Word.insert]

def packLoop (d : Nat) : Nat → U128 → List Nat → U128
  | _, acc, [] => acc
  | j, acc, x :: xs => packLoop d (j+1) (packStep d j acc (Field.word x)) xs

theorem packLoop_eq {d : Nat} (hd : d ≤ 32) {xs : List Nat} (h : Below (2^d) xs)
    (j : Nat) (acc : U128) : packLoop d j acc xs = fill d (d*j) acc xs := by
  induction xs generalizing j acc with
  | nil => rfl
  | cons x xs ih =>
    have hx := Nat.lt_of_lt_of_le (h x (by simp)) (Nat.pow_le_pow_right (by decide) hd)
    have ht : Below (2^d) xs := fun a ha => h a (by simp [ha])
    rw [packLoop, packStep_eq _ _ _ hx, ih ht, Nat.mul_succ, fill]

def encodeBlock (d byteStep : Nat) (xs : List Nat) :=
  writeBlock (packLoop d 0 start xs) byteStep

theorem encodeBlock_exact {d n : Nat} {xs : List Nat} (hd : d ≤ 32)
    (h : Below (2^d) xs) (cap : d * xs.length ≤ 128) (hn : n ≤ 16) :
    encodeBlock d n xs = digits 256 n (value (2^d) xs) := by
  rw [encodeBlock, packLoop_eq hd h, Nat.mul_zero, writeBlock, Memory.toLE,
    Memory.take_peel hn, show start = 0 by rfl, load_exact h cap]

/-- The special case for the ML-KEM 12-bit format is present in the
generated term. No supported ML-DSA width takes that branch. -/
theorem unpackStep_eq {d : Nat} (other : d ≠ 12) (x : U128) (j : Nat) :
    (unpackStep d j x (mask d)).toNat = extract d x j := by
  simp only [unpackStep, ite_eq_right other, mask, extract, lowMask]

def decodeBlock (d byteStep valStep : Nat) (bs : Bytes) : List Nat :=
  let x := readBlock bs byteStep
  let m := mask d
  (List.range valStep).map (fun j => (unpackStep d j x m).toNat)

theorem decodeBlock_exact {d m : Nat} (hd : d < 32) (other : d ≠ 12) (n : Nat)
    {bs : Bytes} (h : Fits 256 m bs) (hm : m ≤ 16) :
    decodeBlock d m n bs = digits (2^d) n (value 256 bs) := by
  have load : (readBlock bs m).toNat = value 256 bs := (Memory.zero_copy hm h).2
  simp only [decodeBlock, unpackStep_eq other]
  rw [← load, ← drain_exact hd]
  rfl

theorem norm_iff (z : List Nat) (bound : Nat) :
    rejectNorm z bound = false ↔ Field.maxNorm z < bound := by
  simp [rejectNorm, ge_iff_le]

theorem cutOK_eq (a b : Nat) : HintCode.cutOK a b = decide (a ≤ b) := by rfl

theorem rowOK_eq (a b : Nat) : HintCode.rowOK a b = decide (a < b) := by rfl

theorem tooLong_eq (c n : Nat) : HintCode.tooLong c n = decide (c > n) := by rfl

theorem nonzero_eq (m : Nat) : HintCode.nonzero m = decide (m > 0) := by rfl

theorem write_eq (row : Vector Bool 256) (j : Nat) :
    HintCode.write row j = row.setIfInBounds j true := by rfl

end MlDsa.Source
