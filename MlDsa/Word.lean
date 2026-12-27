import MlDsa.Radix

/-!
Model the inner loops of module-lattice 0.2.6, src/encoding.rs. The accumulator
has the Rust width even during intermediate steps. `offset` is d * j on entry
to iteration j. Source and destination strides are checked separately.
-/
namespace MlDsa.Word
open Radix

abbrev U128 := BitVec 128

def insert (acc : U128) (offset x : Nat) : U128 :=
  acc ||| (BitVec.ofNat 128 x <<< offset)

def fill (width offset : Nat) (acc : U128) : List Nat → U128
  | [] => acc
  | x :: xs => fill width (offset + width) (insert acc offset x) xs

/-- A legal insertion is addition into disjoint bits, with no overflow. -/
theorem insert_exact {a : U128} {i d x : Nat}
    (ha : a.toNat < 2 ^ i) (hx : x < 2 ^ d) (space : i + d ≤ 128) :
    (insert a i x).toNat = a.toNat + 2 ^ i * x ∧ (insert a i x).toNat < 2 ^ (i + d) := by
  have bnd : a.toNat + 2 ^ i * x < 2 ^ (i + d) := by
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_left (2 ^ i) hx
    rw [Nat.mul_succ] at h
    omega
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) space
  have fit : x < 2 ^ 128 :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have shifted : x <<< i < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    omega
  rw [insert, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt shifted, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
  exact ⟨rfl, bnd⟩

/-- Loop invariant for a partially occupied accumulator. -/
theorem fill_exact {d i : Nat} {a : U128} {xs : List Nat}
    (ha : a.toNat < 2 ^ i) (hx : Below (2 ^ d) xs) (space : i + d * xs.length ≤ 128) :
    (fill d i a xs).toNat = a.toNat + 2 ^ i * value (2 ^ d) xs := by
  induction xs generalizing i a with
  | nil => simp [fill, value]
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ] at space
    obtain ⟨he, hb⟩ := insert_exact (d := d) ha (hx x (by simp)) (by omega)
    rw [fill, ih hb (fun y hy => hx y (by simp [hy])) (by omega), he, value,
      Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem load_exact {d : Nat} {xs : List Nat}
    (h : Below (2 ^ d) xs) (fit : d * xs.length ≤ 128) :
    (fill d 0 0 xs).toNat = value (2 ^ d) xs := by
  rw [fill_exact (by decide) h (by omega)]
  simp

/-- The right shift precedes the truncating cast to u32 and the d-bit mask. -/
def extract (d : Nat) (word : U128) (j : Nat) : Nat :=
  let truncated := (word >>> (d * j)).setWidth 32
  (truncated &&& BitVec.ofNat 32 (2 ^ d - 1)).toNat

theorem extract_exact {d : Nat} (hd : d ≤ 32) (word : U128) (j : Nat) :
    extract d word j = word.toNat / (2 ^ d) ^ j % (2 ^ d) := by
  have hmask : 2 ^ d - 1 < 2 ^ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hd
    omega
  simp only [extract, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hd), Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem digit_at (b n x j : Nat) (h : j < (digits b n x).length) :
    (digits b n x)[j] = x / b ^ j % b := by
  induction n generalizing x j with
  | zero => simp at h
  | succ n ih =>
    cases j with
    | zero => simp [digits]
    | succ j =>
      simp only [digits, List.getElem_cons_succ]
      rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm b]

def drain (d count : Nat) (word : U128) : List Nat :=
  (List.range count).map (extract d word)

theorem drain_exact {d : Nat} (hd : d ≤ 32) (n : Nat) (word : U128) :
    drain d n word = digits (2 ^ d) n word.toNat := by
  apply List.ext_getElem (by simp [drain])
  intro j h₁ h₂
  simp only [drain, List.getElem_map, List.getElem_range, extract_exact hd, digit_at]

/-- Both directions of byte transport use the same word operations. -/
def transcode (src dst count : Nat) (xs : List Nat) : List Nat :=
  drain dst count (fill src 0 0 xs)

theorem transcode_exact {src dst count : Nat} {xs : List Nat}
    (hw : dst ≤ 32) (h : Below (2 ^ src) xs) (fit : src * xs.length ≤ 128) :
    transcode src dst count xs = digits (2 ^ dst) count (value (2 ^ src) xs) := by
  rw [transcode, drain_exact hw, load_exact h fit]

end MlDsa.Word
