import MlDsa.Source.Refinement

/-!
The block algorithm agrees with a single little-endian conversion across
*all* block boundaries, in both directions. The layout matches the type-level
LCM calculation in RustCrypto's module-lattice crate.
-/

namespace MlDsa.Word
open Radix

structure Layout where
  src : Nat
  dst : Nat
  read : Nat
  write : Nat

def Layout.Good (l : Layout) : Prop :=
  0 < l.src ∧ l.src ≤ 32 ∧ 0 < l.dst ∧ l.dst < 32 ∧
  l.src * l.read = l.dst * l.write ∧ l.src * l.read ≤ 128 ∧
  (l.dst = 8 ∨ (l.src = 8 ∧ l.dst ≠ 12))

theorem Layout.shift_safe {l : Layout} (h : l.Good) {j : Nat} (hj : j < l.read) :
    l.src * j < 128 := by
  have := Nat.mul_lt_mul_of_pos_left hj h.1
  exact Nat.lt_of_lt_of_le this h.2.2.2.2.2.1

/-- The final extraction in each chunk still uses a valid u128 shift.
The separate u32 mask shift is covered by the strict destination bound. -/
theorem Layout.extract_shift_safe {l : Layout} (h : l.Good) {j : Nat} (hj : j < l.write) :
    l.dst * j < 128 ∧ l.dst < 32 := by
  obtain ⟨_, _, hd, hw, he, hc, _⟩ := h
  have := Nat.mul_lt_mul_of_pos_left hj hd
  exact ⟨Nat.lt_of_lt_of_le this (he ▸ hc), hw⟩

/-- The runtime path uses both generated Rust blocks. The intermediate
word-only model below proves the same transport in either direction. -/
def Layout.block (l : Layout) (xs : List Nat) : List Nat :=
  if l.dst = 8 then Source.encodeBlock l.src l.write xs
  else Source.decodeBlock l.dst l.read l.write xs

theorem Layout.block_eq {l : Layout} (hl : l.Good) {xs : List Nat}
    (h : Fits (2^l.src) l.read xs) :
    l.block xs = transcode l.src l.dst l.write xs := by
  obtain ⟨_, hs, _, hd, he, hc, kind⟩ := hl
  have fit : l.src * xs.length ≤ 128 := by rw [h.1]; exact hc
  rw [transcode_exact hd h.2 fit, block]
  split
  next out =>
    rw [out] at he ⊢
    exact Source.encodeBlock_exact hs h.2 fit (by omega)
  next out =>
    obtain ⟨inp, other⟩ := kind.resolve_left out
    rw [inp] at h hc ⊢
    exact Source.decodeBlock_exact hd other _ h (by omega)

def run (l : Layout) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, xs =>
    l.block (xs.take l.read) ++ run l n (xs.drop l.read)

theorem run_spec {l : Layout} (hl : l.Good) {n : Nat} {xs : List Nat}
    (hx : Fits (2 ^ l.src) (n * l.read) xs) :
    Fits (2 ^ l.dst) (n * l.write) (run l n xs) ∧
    value (2 ^ l.dst) (run l n xs) = value (2 ^ l.src) xs := by
  have ⟨_, _, _, hd, he, hc, _⟩ := hl
  have cap : (2 ^ l.src) ^ l.read = (2 ^ l.dst) ^ l.write := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, he]
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using hx.1
    simp [this, run, Fits, Below, value]
  | succ n ih =>
    have len := hx.1
    rw [Nat.succ_mul] at len
    have ht : Fits (2 ^ l.src) l.read (xs.take l.read) := by
      exact ⟨by rw [List.length_take, len, Nat.min_eq_left (by omega)],
        fun a ha => hx.2 _ (List.mem_of_mem_take ha)⟩
    have hr : Fits (2 ^ l.src) (n * l.read) (xs.drop l.read) :=
      ⟨by rw [List.length_drop, len]; omega, fun a ha => hx.2 _ (List.mem_of_mem_drop ha)⟩
    obtain ⟨hrec, erec⟩ := ih hr
    have bound := value_lt ht.2
    rw [ht.1, cap] at bound
    rw [run, Layout.block_eq hl ht, transcode_exact hd ht.2 (by rw [ht.1]; exact hc)]
    constructor
    · refine ⟨by rw [List.length_append, length_digits, hrec.1, Nat.succ_mul, Nat.add_comm], ?_⟩
      intro x h
      rcases List.mem_append.mp h with h | h
      · exact (digits_fit (Nat.two_pow_pos l.dst) _ _).2 x h
      · exact hrec.2 x h
    · have split := value_append (2 ^ l.src) (xs.take l.read) (xs.drop l.read)
      rw [List.take_append_drop, ht.1] at split
      rw [value_append, length_digits, value_digits (Nat.two_pow_pos _) bound, erec, ← cap,
        ← split]

theorem run_eq {l : Layout} (hl : l.Good) {n : Nat} {xs : List Nat}
    (hx : Fits (2 ^ l.src) (n * l.read) xs) :
    run l n xs = digits (2 ^ l.dst) (n * l.write) (value (2 ^ l.src) xs) := by
  obtain ⟨hf, he⟩ := run_spec hl hx
  rw [← he, ← hf.1, digits_value hf.2]

/-- The seven different widths in FIPS 204 key, signature and w1 encodings. -/
inductive Width where
  | d3 | d4 | d6 | d10 | d13 | d18 | d20
  deriving Repr, DecidableEq

namespace Width

def bits : Width → Nat
  | d3 => 3 | d4 => 4 | d6 => 6 | d10 => 10 | d13 => 13 | d18 => 18 | d20 => 20

def unit (w : Width) := w.bits * 8 / Nat.gcd w.bits 8
def enc (w : Width) : Layout := ⟨w.bits, 8, w.unit / w.bits, w.unit / 8⟩
def dec (w : Width) : Layout := ⟨8, w.bits, w.unit / 8, w.unit / w.bits⟩
def blocks (w : Width) := 256 / w.enc.read

theorem checked (w : Width) :
    w.enc.Good ∧ w.dec.Good ∧ w.blocks * w.enc.read = 256 ∧
    w.blocks * w.enc.write = 32 * w.bits := by
  cases w <;> unfold Layout.Good <;> decide

/-- One theorem covers whole polynomials and their concatenation into vectors. -/
theorem pack_refines (w : Width) (k : Nat) {xs : List Nat}
    (h : (packed (k * 32) w.bits).valid xs) :
    run w.enc (k * w.blocks) xs = (packed (k * 32) w.bits).encode xs := by
  obtain ⟨good, _, r, s⟩ := w.checked
  change Fits (2 ^ w.bits) (k * 32 * 8) xs at h
  rw [Nat.mul_assoc] at h
  rw [run_eq good (by rw [Nat.mul_assoc, r]; exact h),
    Nat.mul_assoc, s, ← Nat.mul_assoc]
  rfl

theorem unpack_refines (w : Width) (k : Nat) {bs : Bytes}
    (h : Fits 256 (k * 32 * w.bits) bs) :
    (packed (k * 32) w.bits).decode bs = some (run w.dec (k * w.blocks) bs) := by
  obtain ⟨_, good, r, s⟩ := w.checked
  have hr : w.blocks * w.dec.read = 32 * w.bits := s
  have hs : w.blocks * w.dec.write = 256 := r
  rw [run_eq good (by rw [Nat.mul_assoc, hr, ← Nat.mul_assoc]; exact h),
    Nat.mul_assoc, hs]
  change (if Fits 256 (k * 32 * w.bits) bs then
    some (digits (2 ^ w.bits) (k * 32 * 8) (value 256 bs)) else none) = _
  rw [ite_eq_left h, Nat.mul_assoc]
  rfl

end Width
end MlDsa.Word
