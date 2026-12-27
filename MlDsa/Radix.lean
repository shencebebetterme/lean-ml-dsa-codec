import MlDsa.Codec

/-! Little-endian conversion with an explicit digit count, including leading zeroes. -/

namespace MlDsa.Radix

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + b * value b xs

def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % b :: digits b n (x / b)

@[simp] theorem length_digits (b n x : Nat) : (digits b n x).length = n := by
  induction n generalizing x <;> simp_all [digits]

theorem digits_fit {b : Nat} (hb : 0 < b) (n x : Nat) : Fits b n (digits b n x) := by
  refine ⟨length_digits .., ?_⟩
  induction n generalizing x with
  | zero => simp [digits, Below]
  | succ n ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact Nat.mod_lt x hb
    · exact ih _ _ h

theorem value_lt {b : Nat} {xs : List Nat} (h : Below b xs) :
    value b xs < b ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    have hm := Nat.mul_le_mul_left b hxs
    rw [Nat.mul_succ] at hm
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, value]
    omega

theorem digits_value {b : Nat} {xs : List Nat} (h : Below b xs) :
    digits b xs.length (value b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hb : 0 < b := by omega
    rw [List.length_cons, digits, value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add,
      ih (fun y hy => h _ (by simp [hy]))]

theorem value_digits {b n x : Nat} (hb : 0 < b) (hx : x < b ^ n) :
    value b (digits b n x) = x := by
  induction n generalizing x with
  | zero => simp [digits, value]; simp at hx; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    rw [digits, value, ih ((Nat.div_lt_iff_lt_mul hb).mpr hx), Nat.mod_add_div]

theorem value_append (b : Nat) (xs ys : List Nat) :
    value b (xs ++ ys) = value b xs + b ^ xs.length * value b ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ, Nat.mul_add,
      Nat.add_assoc, Nat.mul_assoc]
    rw [Nat.mul_left_comm b (b ^ xs.length)]

/-- Rebase at equal capacity. The two sides need not have equal digit counts. -/
theorem convert_back {a b n m : Nat} {xs : List Nat} (hb : 0 < b)
    (capacity : a ^ n = b ^ m) (h : Fits a n xs) :
    digits a n (value b (digits b m (value a xs))) = xs := by
  have bound := value_lt h.2
  rw [h.1, capacity] at bound
  rw [value_digits hb bound, ← h.1, digits_value h.2]

/-- Rebase a multiple of eight coefficients at once. Unused codes for a
non-power-of-two range are handled by a separate semantic restriction. -/
def packed (groups width : Nat) : Codec (List Nat) where
  size := groups * width
  valid := Fits (2 ^ width) (groups * 8)
  encode xs := digits 256 (groups * width) (value (2 ^ width) xs)
  decode bs :=
    if Fits 256 (groups * width) bs then
      some (digits (2 ^ width) (groups * 8) (value 256 bs))
    else none
  fits _ _ := digits_fit (by decide) _ _
  exact bs xs := by
    have cap : (2 ^ width) ^ (groups * 8) = 256 ^ (groups * width) := by
      change (2 ^ width) ^ (groups * 8) = (2 ^ 8) ^ (groups * width)
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_left_comm width, Nat.mul_left_comm 8,
        Nat.mul_comm width]
    constructor
    · split
      next h =>
        intro he
        cases Option.some.inj he
        exact ⟨digits_fit (Nat.pow_pos (by decide)) _ _,
          convert_back (Nat.pow_pos (by decide)) cap.symm h⟩
      next => simp
    · rintro ⟨hv, rfl⟩
      rw [ite_eq_left (digits_fit (by decide) _ _), convert_back (by decide) cap hv]

end MlDsa.Radix
