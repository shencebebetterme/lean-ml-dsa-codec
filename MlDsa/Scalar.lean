import Std

/-!
Unsigned u32 operations underlying range encoding and the response norm.
A conditional selection has only its value semantics here. The model makes
no timing assumption about how Rust implements a selection.
-/
namespace MlDsa.Field

abbrev q : Nat := 8380417
abbrev U32 := BitVec 32
abbrev word (x : Nat) := BitVec.ofNat 32 x

theorem word_val {x : Nat} (h : x < 2^32) : (word x).toNat = x := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem q_val : (word q).toNat = q := by decide

def smallReduce (v : U32) : U32 :=
  v - (if v < word q then 0 else word q)

def sub (x y : Nat) : Nat :=
  (smallReduce (word x + word q - word y)).toNat

theorem smallReduce_val (v : U32) : (smallReduce v).toNat =
    if v.toNat < q then v.toNat else v.toNat - q := by
  unfold smallReduce
  simp only [BitVec.lt_def, q_val]
  split
  · simp
  next h =>
    have le : word q ≤ v := by rw [BitVec.le_def, q_val]; omega
    rw [BitVec.toNat_sub_of_le le, q_val]

/-- Canonical inputs leave enough headroom for the addition and enough
offset for the subtraction. Both are ordinary unsigned operations. -/
theorem sub_val {x y : Nat} (hx : x < q) (hy : y < q) :
    sub x y = (let t := x + q - y; if t < q then t else t - q) := by
  have he : (word x + word q).toNat = x + q := by
    rw [BitVec.toNat_add, q_val, word_val (by unfold q at hx; omega)]
    exact Nat.mod_eq_of_lt (by unfold q at *; omega)
  have hw : (word y).toNat = y := word_val (by unfold q at hy; omega)
  have le : word y ≤ word x + word q := by rw [BitVec.le_def, he, hw]; omega
  rw [sub, smallReduce_val, BitVec.toNat_sub_of_le le, he, hw]

def normWord (v : U32) := if v ≤ word q >>> 1 then v else word q - v

def norm (y : Nat) := (normWord (word y)).toNat

theorem norm_val {y : Nat} (hy : y < q) : norm y = if y ≤ q / 2 then y else q - y := by
  have hw : (word y).toNat = y := word_val (by unfold q at hy; omega)
  have le : word y ≤ word q := by rw [BitVec.le_def, q_val, hw]; omega
  simp only [norm, normWord, BitVec.le_def, hw, show (word q >>> 1).toNat = q / 2 by decide]
  split
  · exact hw
  · rw [BitVec.toNat_sub_of_le le, q_val, hw]

def maxStep (acc x : U32) : U32 := if acc > x then acc else x

theorem maxStep_lt (a b : U32) (limit : Nat) :
    (maxStep a b).toNat < limit ↔ a.toNat < limit ∧ b.toNat < limit := by
  unfold maxStep
  split
  · next h => rw [gt_iff_lt, BitVec.lt_def] at h; omega
  · next h => rw [gt_iff_lt, BitVec.lt_def] at h; omega

def maxNorm (xs : List Nat) :=
  ((xs.map (normWord ∘ word)).foldl maxStep 0).toNat

theorem fold_lt (xs : List Nat) (a : U32) (limit : Nat) :
    ((xs.map (normWord ∘ word)).foldl maxStep a).toNat < limit ↔
      a.toNat < limit ∧ ∀ x ∈ xs, norm x < limit := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, maxStep_lt]
    simp [Function.comp_apply, norm, and_assoc]

theorem maxNorm_lt (xs : List Nat) {limit : Nat} (positive : 0 < limit) :
    maxNorm xs < limit ↔ ∀ x ∈ xs, norm x < limit := by
  rw [maxNorm, fold_lt, and_iff_right (by simpa using positive)]

end MlDsa.Field
