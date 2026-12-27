import Std

/-!
A fixed-width codec is a partial bijection between a semantic domain and its
canonical byte strings. Keeping the domain explicit lets us state *both*
directions without making any assumptions about a decoder's input.
-/

namespace MlDsa

abbrev Bytes := List Nat

abbrev Below (base : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < base
abbrev Fits (base n : Nat) (xs : List Nat) : Prop := xs.length = n ∧ Below base xs

structure Codec (α : Type) where
  size : Nat
  valid : α → Prop
  encode : α → Bytes
  decode : Bytes → Option α
  fits : ∀ x, valid x → Fits 256 size (encode x)
  exact : ∀ bs x, decode bs = some x ↔ valid x ∧ encode x = bs

namespace Codec
variable {α β : Type} (c : Codec α)

theorem roundtrip {x : α} (hx : c.valid x) : c.decode (c.encode x) = some x :=
  (c.exact _ _).mpr ⟨hx, rfl⟩

theorem canonical {bs : Bytes} {x : α} (hx : c.decode bs = some x) : c.encode x = bs :=
  ((c.exact _ _).mp hx).2

theorem accepted_fits {bs : Bytes} {x : α} (hx : c.decode bs = some x) :
    Fits 256 c.size bs := by
  obtain ⟨hv, rfl⟩ := (c.exact _ _).mp hx
  exact c.fits _ hv

theorem injective {x y : α} (hx : c.valid x) (hy : c.valid y)
    (he : c.encode x = c.encode y) : x = y := by
  have hr := c.roundtrip hx
  rw [he, c.roundtrip hy] at hr
  exact (Option.some.inj hr).symm

theorem rejects_iff (bs : Bytes) :
    c.decode bs = none ↔ ¬ ∃ x, c.valid x ∧ c.encode x = bs := by
  simp only [← c.exact]
  cases c.decode bs <;> simp

/-- An opaque field, used for the seed, hash and challenge portions. -/
def raw (n : Nat) : Codec Bytes where
  size := n
  valid := Fits 256 n
  encode := id
  decode bs := if Fits 256 n bs then some bs else none
  fits _ hx := hx
  exact bs x := by
    split <;> simp_all [eq_comm] <;> grind

/-- Decode each side exactly, so a valid prefix cannot absorb trailing bytes. -/
def pair (d : Codec β) : Codec (α × β) where
  size := c.size + d.size
  valid p := c.valid p.1 ∧ d.valid p.2
  encode p := c.encode p.1 ++ d.encode p.2
  decode bs := (c.decode (bs.take c.size)).bind fun x =>
    (d.decode (bs.drop c.size)).map (x, ·)
  fits p h := by
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hxl, hxb⟩ := c.fits _ hx
    obtain ⟨hyl, hyb⟩ := d.fits _ hy
    exact ⟨by simp [hxl, hyl], by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hxb _ h
      · exact hyb _ h⟩
  exact bs p := by
    rcases p with ⟨x, y⟩
    constructor
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
      rintro ⟨a, ha, b, hb, rfl, rfl⟩
      obtain ⟨h1, e1⟩ := (c.exact _ _).mp ha
      obtain ⟨h2, e2⟩ := (d.exact _ _).mp hb
      exact ⟨⟨h1, h2⟩, by rw [e1, e2, List.take_append_drop]⟩
    · rintro ⟨⟨hx, hy⟩, rfl⟩
      have len := (c.fits _ hx).1
      simp [← len, c.roundtrip hx, d.roundtrip hy]

/-- Add a decidable semantic check without changing the representation. -/
def restrict (p : α → Prop) [DecidablePred p] : Codec α where
  size := c.size
  valid x := c.valid x ∧ p x
  encode := c.encode
  decode bs := (c.decode bs).filter (fun x => decide (p x))
  fits x h := c.fits x h.1
  exact bs x := by
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq, c.exact]
    grind

/-- Transport a codec across mutually inverse maps on the two valid domains. -/
def via (v : β → Prop) (f : β → α) (g : α → β)
    (forward : ∀ x, v x → c.valid (f x) ∧ g (f x) = x)
    (backward : ∀ y, c.valid y → v (g y) ∧ f (g y) = y) : Codec β where
  size := c.size
  valid := v
  encode x := c.encode (f x)
  decode bs := (c.decode bs).map g
  fits x h := c.fits _ (forward _ h).1
  exact bs x := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hv, he⟩ := (c.exact _ _).mp hy
      obtain ⟨hv', hi⟩ := backward _ hv
      exact ⟨hv', by rw [hi, he]⟩
    · rintro ⟨hv, rfl⟩
      obtain ⟨hf, hg⟩ := forward _ hv
      exact ⟨_, c.roundtrip hf, hg⟩

end Codec
end MlDsa
