import MlDsa.Codec

/-!
A codec refinement may expose a different field representation. The encode
side assumes a valid semantic value. The decode side quantifies over all
input lists, including malformed lengths and entries outside the byte range.
-/
namespace MlDsa

structure Implementation {α : Type} (spec : Codec α) (β : Type) where
  represent : α → β
  encode : β → Bytes
  decode : Bytes → Option β
  encode_eq : ∀ x, spec.valid x → encode (represent x) = spec.encode x
  decode_eq : ∀ bs, decode bs = (spec.decode bs).map represent

namespace Implementation
variable {α β γ δ : Type} {spec : Codec α} {next : Codec γ}

/-- Useful for raw bytes and other components already proved separately. -/
def same (c : Codec α) : Implementation c α where
  represent := id
  encode := c.encode
  decode := c.decode
  encode_eq _ _ := rfl
  decode_eq bs := by simp

variable (impl : Implementation spec β)

theorem roundtrip {x : α} (valid : spec.valid x) :
    impl.decode (impl.encode (impl.represent x)) = some (impl.represent x) := by
  rw [impl.encode_eq x valid, impl.decode_eq, spec.roundtrip valid]
  rfl

theorem canonical {bs : Bytes} {value : β} (ok : impl.decode bs = some value) :
    impl.encode value = bs := by
  rw [impl.decode_eq, Option.map_eq_some_iff] at ok
  obtain ⟨x, hx, rfl⟩ := ok
  obtain ⟨valid, exactBytes⟩ := (spec.exact bs x).mp hx
  exact (impl.encode_eq x valid).trans exactBytes

theorem rejects_iff (bs : Bytes) : impl.decode bs = none ↔ spec.decode bs = none := by
  rw [impl.decode_eq]
  cases spec.decode bs <;> simp

/-- A successful implementation parse cannot lose a valid field distinction. -/
theorem represent_injective {x y : α} (hx : spec.valid x) (hy : spec.valid y)
    (eq : impl.represent x = impl.represent y) : x = y := by
  apply spec.injective hx hy
  rw [← impl.encode_eq x hx, ← impl.encode_eq y hy, eq]

def pair (other : Implementation next δ) : Implementation (spec.pair next) (β × δ) where
  represent := Prod.map impl.represent other.represent
  encode x := impl.encode x.1 ++ other.encode x.2
  decode bs := (impl.decode (bs.take spec.size)).bind fun x =>
    (other.decode (bs.drop spec.size)).map (x, ·)
  encode_eq x hx := by
    simp only [Prod.map, impl.encode_eq _ hx.1, other.encode_eq _ hx.2]
    rfl
  decode_eq bs := by
    simp only [Codec.pair, impl.decode_eq, other.decode_eq]
    cases spec.decode (bs.take spec.size) <;> cases next.decode (bs.drop spec.size) <;> rfl

/-- A field-level check can move across the refinement when it agrees on
reachable values. The implementation can choose a different decision procedure. -/
def guard (p : α → Prop) [DecidablePred p] (test : β → Prop) [DecidablePred test]
    (agree : ∀ x, spec.valid x → (p x ↔ test (impl.represent x))) :
    Implementation (spec.restrict p) β where
  represent := impl.represent
  encode := impl.encode
  decode bs := (impl.decode bs).filter (fun x => decide (test x))
  encode_eq x hx := impl.encode_eq x hx.1
  decode_eq bs := by
    rw [impl.decode_eq]
    simp only [Codec.restrict]
    cases hd : spec.decode bs with
    | none => rfl
    | some x =>
      have eq := agree x ((spec.exact bs x).mp hd).1
      simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, eq]
      split <;> rfl

end Implementation
end MlDsa
