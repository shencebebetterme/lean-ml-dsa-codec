import MlDsa.Hint
import MlDsa.Range

/-! Fixed ML-DSA parameter sets and the wire formats of FIPS 204 §7.2. -/
namespace MlDsa

inductive Level where
  | dsa44 | dsa65 | dsa87
  deriving Repr, DecidableEq

structure Params where
  k : Nat
  l : Nat
  challenge : Nat
  cap : Nat
  eta : Nat
  tau : Nat
  gamma : Nat
  etaWidth : Word.Width
  zWidth : Word.Width
  wWidth : Word.Width
  wMax : Nat
  deriving Repr

def Level.params : Level → Params
  | dsa44 => ⟨4, 4, 32, 80, 2, 39, 2^17, .d3, .d18, .d6, 43⟩
  | dsa65 => ⟨6, 5, 48, 55, 4, 49, 2^19, .d4, .d20, .d4, 15⟩
  | dsa87 => ⟨8, 7, 64, 75, 2, 60, 2^19, .d3, .d20, .d4, 15⟩

def Params.bound (p : Params) := p.gamma - p.tau * p.eta

abbrev PublicKey := Bytes × List Nat
abbrev ExpandedKey := Bytes × Bytes × Bytes × List Int × List Int × List Int
abbrev Signature := Bytes × List Int × Hint.Rows

namespace Level

variable (s : Level)

def publicKey : Codec PublicKey :=
  (Codec.raw 32).pair (simple s.params.k .d10 1023)

def secretVector (k : Nat) : Codec (List Int) :=
  signed k s.params.etaWidth s.params.eta s.params.eta (by cases s <;> decide)

/-- Only the expanded key format. This does not decode PKCS#8 or the 32-byte seed. -/
def expandedKey : Codec ExpandedKey :=
  (Codec.raw 32).pair <| (Codec.raw 32).pair <| (Codec.raw 64).pair <|
  (s.secretVector s.params.l).pair <| (s.secretVector s.params.k).pair <|
  signed s.params.k .d13 4095 4096 (by decide)

def w1 : Codec (List Nat) :=
  simple s.params.k s.params.wWidth s.params.wMax

def response : Codec (List Int) :=
  signed s.params.l s.params.zWidth (s.params.gamma - 1) s.params.gamma
    (by cases s <;> decide)

def hint : Codec Hint.Rows :=
  Hint.codec s.params.k s.params.cap (by cases s <;> decide)

/-- Algorithm 27 alone, before verification checks. -/
def signature : Codec Signature :=
  (Codec.raw s.params.challenge).pair (s.response.pair s.hint)

abbrev NormOK (z : List Int) : Prop := ∀ x ∈ z, x.natAbs < s.params.bound

/-- RustCrypto 0.1.3 checks the response norm inside Signature::decode. -/
def rustSignature : Codec Signature :=
  s.signature.restrict (fun sig => s.NormOK sig.2.1)

theorem rust_decode_iff (bs : Bytes) (sig : Signature) :
    s.rustSignature.decode bs = some sig ↔
    s.signature.decode bs = some sig ∧ s.NormOK sig.2.1 := by
  simp only [rustSignature, Codec.restrict, Option.filter_eq_some_iff, decide_eq_true_eq]

/-- Characterization independent of the component codec implementations. -/
theorem signature_exact (bs c : Bytes) (z : List Int) (h : Hint.Rows) :
    s.rustSignature.decode bs = some (c, z, h) ↔
      Fits 256 s.params.challenge c ∧ z.length = s.params.l * 256 ∧
      s.NormOK z ∧ Hint.Valid s.params.k s.params.cap h ∧
      s.signature.encode (c, z, h) = bs := by
  rw [rust_decode_iff, Codec.exact]
  change (((Fits 256 s.params.challenge c ∧
    ((z.length = s.params.l * 256 ∧ ∀ x ∈ z, InRange (s.params.gamma - 1) s.params.gamma x) ∧
    Hint.Valid s.params.k s.params.cap h)) ∧ _) ∧ s.NormOK z) ↔ _
  constructor
  · rintro ⟨⟨⟨hc, ⟨hl, _⟩, hh⟩, he⟩, hn⟩
    exact ⟨hc, hl, hn, hh, he⟩
  · rintro ⟨hc, hl, hn, hh, he⟩
    refine ⟨⟨⟨hc, ⟨hl, ?_⟩, hh⟩, he⟩, hn⟩
    intro x hx
    have hb := hn x hx
    unfold Params.bound at hb
    unfold InRange
    omega

theorem rust_norm_iff {z : List Int} (h : s.response.valid z) :
    s.NormOK z ↔ ∀ x ∈ z, Field.norm (Field.reprZ x) < s.params.bound := by
  have small : s.params.gamma ≤ Field.q / 2 := by cases s <;> decide
  have eq (x : Int) (hx : x ∈ z) : Field.norm (Field.reprZ x) = x.natAbs := by
    apply Field.norm_exact
    have := h.2 x hx
    omega
  exact ⟨fun hn x hx => by rw [eq x hx]; exact hn x hx,
    fun hn x hx => by rw [← eq x hx]; exact hn x hx⟩

def lengths : Nat × Nat × Nat × Nat :=
  (s.publicKey.size, s.expandedKey.size, s.rustSignature.size, s.w1.size)

theorem lengths_checked : s.lengths = match s with
    | .dsa44 => (1312, 2560, 2420, 768)
    | .dsa65 => (1952, 4032, 3309, 768)
    | .dsa87 => (2592, 4896, 4627, 1024) := by
  cases s <;> rfl

end Level
end MlDsa
