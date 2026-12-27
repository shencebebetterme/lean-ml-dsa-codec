import MlDsa.Scalar
import CryptoAutomation.Sequence
import MlDsa.Chunks

/-!
FIPS 204 Algorithms 16–19. A range may leave unused codes, for example
eta = 2 uses only 0 through 4 in a 3-bit field. Treat out-of-range digits
as a decoding error, including when the upstream interface assumes valid keys.
-/

namespace MlDsa
open Radix Word

def simple (k : Nat) (w : Width) (bound : Nat) : Codec (List Nat) :=
  (packed (k * 32) w.bits).restrict (Below (bound + 1))

def offset (b : Nat) (x : Int) : Nat := ((b : Int) - x).toNat
def unoffset (b x : Nat) : Int := (b : Int) - x

abbrev InRange (a b : Nat) (x : Int) : Prop := -(a : Int) ≤ x ∧ x ≤ (b : Int)

def signed (k : Nat) (w : Width) (a b : Nat) (cap : a + b < 2 ^ w.bits) :
    Codec (List Int) :=
  (simple k w (a + b)).via
    (fun xs => xs.length = k * 256 ∧ ∀ x ∈ xs, InRange a b x)
    (List.map (offset b)) (List.map (unoffset b))
    (by
      intro xs h
      obtain ⟨hl, hr⟩ := h
      refine ⟨⟨⟨by rw [List.length_map, hl, Nat.mul_assoc], ?_⟩, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := hr x hx
        unfold offset
        omega
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := hr x hx
        unfold offset
        omega
      · map_step x hx
        have := hr x hx
        simp only [offset, unoffset]
        omega)
    (by
      intro ys h
      change Fits (2 ^ w.bits) (k * 32 * 8) ys ∧ Below (a + b + 1) ys at h
      obtain ⟨⟨hl, _⟩, hb⟩ := h
      refine ⟨⟨by rw [List.length_map, hl, Nat.mul_assoc], ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := hb y hy
        unfold InRange unoffset
        omega
      · map_step y hy
        have := hb y hy
        simp only [offset, unoffset]
        omega)

/-! Modular representatives used by ml-dsa::algebra::BaseField. -/
namespace Field

def reprZ (x : Int) : Nat := if x < 0 then (q + x).toNat else x.toNat

theorem repr_lt {x : Int} {a b : Nat} (small : a + b < q) (hx : InRange a b x) :
    reprZ x < q := by
  unfold InRange at hx
  unfold reprZ
  split <;> omega

theorem offset_exact {x : Int} {a b : Nat} (small : a + b < q) (hx : InRange a b x) :
    reprZ x < q ∧ (reprZ x ≤ b ∨ q - a ≤ reprZ x) ∧
    b + q < 2 ^ 32 ∧ sub b (reprZ x) = offset b x := by
  rw [sub_val (by omega) (repr_lt small hx)]
  unfold InRange at hx
  unfold q at small
  simp only [offset, reprZ, q]
  split <;> split <;> omega

theorem unoffset_exact {y a b : Nat} (small : a + b < q) (hy : y ≤ a + b) :
    sub b y = reprZ (unoffset b y) := by
  rw [sub_val (by omega) (by omega)]
  unfold q at small
  unfold unoffset
  simp only [reprZ, q]
  split <;> split <;> omega

theorem norm_exact {x : Int} (h : x.natAbs ≤ q / 2) : norm (reprZ x) = x.natAbs := by
  have hr : reprZ x < q := by
    unfold q at h
    simp only [reprZ, q]
    split <;> omega
  rw [norm_val hr]
  unfold q at h
  simp only [reprZ, q]
  split <;> split <;> omega

end Field
end MlDsa
