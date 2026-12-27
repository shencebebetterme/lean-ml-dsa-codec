import MlDsa.RustHint
import CryptoAutomation.Sequence
import MlDsa.Formats

/-!
End-to-end refinement for the signature format. The implementation side uses
modular representatives, u128 blocks and a norm check over unsigned values.
The specification side uses signed integers and one little-endian conversion.
The implementation preflights global cuts and fills dense hint rows.
-/
namespace MlDsa.Rust
open Word Radix

abbrev Fields := Bytes × List Nat × Hint.Rows
def toFields (sig : Signature) : Fields := (sig.1, sig.2.1.map Field.reprZ, sig.2.2)

variable (s : Level)

def encode (sig : Fields) : Bytes :=
  let w := s.params.zWidth
  let digits := sig.2.1.map (Field.sub s.params.gamma)
  sig.1 ++ (run w.enc (s.params.l * w.blocks) digits ++ RustHint.encode s.params.cap sig.2.2)

private theorem small :
    s.params.gamma - 1 + s.params.gamma < Field.q := by cases s <;> decide

private theorem capacity :
    s.params.gamma - 1 + s.params.gamma + 1 = 2 ^ s.params.zWidth.bits := by
  cases s <;> decide

private theorem offset_lt {x : Int} {a b : Nat} (hx : InRange a b x) :
    offset b x < a + b + 1 := by
  unfold offset
  omega

private theorem field_offset {zs : List Int} (hz : s.response.valid zs) :
    (zs.map Field.reprZ).map (Field.sub s.params.gamma) = zs.map (offset s.params.gamma) :=
  CryptoAutomation.Sequence.map_eq (fun x hx => (Field.offset_exact (small s) (hz.2 x hx)).2.2.2)

private theorem valid_digits {zs : List Int} (hz : s.response.valid zs) :
    (packed (s.params.l * 32) s.params.zWidth.bits).valid (zs.map (offset s.params.gamma)) := by
  refine ⟨by rw [List.length_map, hz.1, Nat.mul_assoc], ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [← capacity]
  exact offset_lt (hz.2 x hx)

theorem encodeZ_exact {zs : List Int} (hz : s.response.valid zs) :
    run s.params.zWidth.enc (s.params.l * s.params.zWidth.blocks)
      ((zs.map Field.reprZ).map (Field.sub s.params.gamma)) = s.response.encode zs := by
  rw [field_offset s hz]
  exact s.params.zWidth.pack_refines _ (valid_digits s hz)

theorem encode_exact {sig : Signature} (hv : s.signature.valid sig) :
    encode s (toFields sig) = s.signature.encode sig := by
  have he : RustHint.encode s.params.cap sig.2.2 = s.hint.encode sig.2.2 :=
    RustHint.encode_eq (by cases s <;> decide) hv.2.2
  simp only [encode, toFields, he]
  exact congrArg (fun zs => sig.1 ++ (zs ++ s.hint.encode sig.2.2)) (encodeZ_exact s hv.2.1)

def zBytes := s.params.l * 32 * s.params.zWidth.bits

def decodeZ (bs : Bytes) : Option (List Nat) :=
  if Fits 256 (zBytes s) bs then
    let w := s.params.zWidth
    some ((run w.dec (s.params.l * w.blocks) bs).map (Field.sub s.params.gamma))
  else none

theorem decodeZ_exact (bs : Bytes) :
    decodeZ s bs = (s.response.decode bs).map (List.map Field.reprZ) := by
  let p := packed (s.params.l * 32) s.params.zWidth.bits
  change _ = (((p.decode bs).filter fun ds =>
      decide (Below (s.params.gamma - 1 + s.params.gamma + 1) ds)).map
      (List.map (unoffset s.params.gamma))).map (List.map Field.reprZ)
  unfold decodeZ
  split
  next h =>
    have he := s.params.zWidth.unpack_refines _ h
    have hd := ((p.exact _ _).mp he).1.2
    have hb := hd
    rw [← capacity s] at hb
    rw [show p.decode bs = _ from he, Option.filter_some, decide_eq_true hb]
    simp only [ite_true, Option.map_some, List.map_map]
    apply congrArg some
    apply List.map_congr_left
    intro x hx
    exact Field.unoffset_exact (small s) (Nat.le_of_lt_succ (hb x hx))
  next h =>
    have hn : p.decode bs = none := by
      exact ite_eq_right h
    rw [hn]
    rfl

abbrev Bounded (z : List Nat) : Prop := Source.rejectNorm z s.params.bound = false

def decode (bs : Bytes) : Option Fields :=
  let c := Codec.raw s.params.challenge
  let tail := bs.drop c.size
  (c.decode (bs.take c.size)).bind fun hash =>
    (decodeZ s (tail.take (zBytes s))).bind fun z =>
      (RustHint.decode s.params.k s.params.cap (tail.drop (zBytes s))).bind fun h =>
        if Bounded s z then some (hash, z, h) else none

/-- Includes all failures, even for lengths other than a signature's size. -/
theorem decode_exact (bs : Bytes) :
    decode s bs = (s.rustSignature.decode bs).map toFields := by
  let c := Codec.raw s.params.challenge
  let tail := bs.drop c.size
  have he : ∀ bytes, RustHint.decode s.params.k s.params.cap bytes = s.hint.decode bytes :=
    RustHint.decode_eq _ _ (by cases s <;> decide)
  simp only [decode, he]
  let prefixResult := c.decode (bs.take c.size)
  let hintResult := s.hint.decode (tail.drop (zBytes s))
  let zInput := tail.take (zBytes s)
  change (prefixResult.bind fun hash =>
    (decodeZ s zInput).bind fun z => hintResult.bind fun h =>
      if Bounded s z then some (hash, z, h) else none) =
    ((prefixResult.bind fun hash =>
      ((s.response.decode zInput).bind fun z =>
        hintResult.map (z, ·)).map (hash, ·)).filter fun sig =>
          decide (s.NormOK sig.2.1)).map toFields
  rw [decodeZ_exact]
  cases prefixResult with
  | none => rfl
  | some c' =>
    cases hz : s.response.decode zInput with
    | none => rfl
    | some z =>
      have hv := ((s.response.exact _ _).mp hz).1
      have test : Bounded s (z.map Field.reprZ) ↔ s.NormOK z := by
        rw [s.rust_norm_iff hv, Bounded, Source.norm_iff, Field.maxNorm_lt _ (by cases s <;> decide)]
        simp
      cases hintResult with
      | none => rfl
      | some h =>
        simp only [Option.bind_some, Option.map_some, Option.filter_some, decide_eq_true_eq]
        simp only [test]
        split <;> rfl

theorem roundtrip {sig : Signature} (hv : s.rustSignature.valid sig) :
    decode s (encode s (toFields sig)) = some (toFields sig) := by
  rw [encode_exact s hv.1, decode_exact]
  exact congrArg (Option.map toFields) (s.rustSignature.roundtrip hv)

/-- No unconsumed bytes or alternative wire representation on success. -/
theorem canonical {bs : Bytes} {f : Fields} (h : decode s bs = some f) :
    encode s f = bs := by
  rw [decode_exact, Option.map_eq_some_iff] at h
  obtain ⟨sig, hsig, rfl⟩ := h
  obtain ⟨hv, he⟩ := (s.rustSignature.exact _ _).mp hsig
  exact (encode_exact s hv.1).trans he

end MlDsa.Rust
