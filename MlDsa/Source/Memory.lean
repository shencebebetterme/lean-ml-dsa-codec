import MlDsa.Word

/-!
Value semantics for u128 little-endian byte conversion and a prefix copy.
The Rust copy requires equal slice lengths. The block proof supplies that
precondition, plus the 16-byte capacity bound.
-/
namespace MlDsa.Source.Memory
open Word Radix

/-- Read the low byte, then continue with a logical right shift. -/
def peel : Nat → U128 → Bytes
  | 0, _ => []
  | n+1, x => (x.setWidth 8).toNat :: peel n (x >>> 8)

def toLE (x : U128) := peel 16 x

theorem take_peel {k n : Nat} (hk : k ≤ n) (x : U128) :
    (peel n x).take k = digits 256 k x.toNat := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [peel, List.take_succ_cons, ih (by omega), digits, BitVec.toNat_setWidth,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[simp] theorem toLE_length (x : U128) : (toLE x).length = 16 := by
  have len (n : Nat) (a : U128) : (peel n a).length = n := by
    induction n generalizing a <;> simp_all [peel]
  exact len 16 _

/-- Zero-extend a u8 and place the remaining bytes above it. -/
def fromLE : Bytes → U128
  | [] => 0
  | b :: bs => (BitVec.ofNat 8 b).setWidth 128 ||| (fromLE bs <<< 8)

theorem fromLE_exact {bs : Bytes} (fit : bs.length ≤ 16) (h : Below 256 bs) :
    (fromLE bs).toNat = value 256 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at fit
    have hb := h b (by simp)
    have ht : Below 256 bs := fun x hx => h x (by simp [hx])
    have step := ih (by omega) ht
    have low : ((BitVec.ofNat 8 b).setWidth 128).toNat = b := by
      rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    have high : (fromLE bs).toNat < 2 ^ (8 * bs.length) := by
      rw [step, Nat.pow_mul]
      exact value_lt ht
    have result := CryptoAutomation.Packing.insert
      (a := (BitVec.ofNat 8 b).setWidth 128) (i := 8)
      (by rw [low]; exact hb) high (show 8 + 8 * bs.length ≤ 128 by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, low, step] at result
    exact result.1

def copyPrefix (dst : Bytes) (count : Nat) (src : Bytes) : Bytes :=
  src ++ dst.drop count

theorem zero_copy {bs : Bytes} {n : Nat} (fit : n ≤ 16) (h : Fits 256 n bs) :
    Fits 256 16 (copyPrefix (List.replicate 16 0) n bs) ∧
    (fromLE (copyPrefix (List.replicate 16 0) n bs)).toNat = value 256 bs := by
  rw [copyPrefix, List.drop_replicate]
  have hc : Fits 256 16 (bs ++ List.replicate (16-n) 0) := by
    refine ⟨by rw [List.length_append, List.length_replicate, h.1]; omega, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h' | h'
    · exact h.2 x h'
    · rw [(List.mem_replicate.mp h').2]
      decide
  have hz (k : Nat) : value 256 (List.replicate k 0) = 0 := by
    induction k <;> simp_all [List.replicate_succ, value]
  refine ⟨hc, ?_⟩
  rw [fromLE_exact (Nat.le_of_eq hc.1) hc.2, value_append, hz, Nat.mul_zero, Nat.add_zero]

end MlDsa.Source.Memory
