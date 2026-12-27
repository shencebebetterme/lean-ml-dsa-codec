import MlDsa.Implementation
import MlDsa.Rust

/-!
Word-level realizations for the public key, expanded key, w1 and signature.
Invalid digits are explicit failures of the checked interface. Rust's raw
key loaders assume well-formed inputs, so runtime comparisons use valid keys.
-/
namespace MlDsa.Rust
open Radix Word

def packedImpl (k : Nat) (w : Width) :
    Implementation (packed (k * 32) w.bits) (List Nat) where
  represent := id
  encode := run w.enc (k * w.blocks)
  decode bs :=
    if Fits 256 (k * 32 * w.bits) bs then some (run w.dec (k * w.blocks) bs) else none
  encode_eq _ hx := w.pack_refines k hx
  decode_eq bs := by
    split
    next h => rw [w.unpack_refines k h]; rfl
    next h =>
      have hn : (packed (k * 32) w.bits).decode bs = none := ite_eq_right h
      rw [hn]
      rfl

def simpleImpl (k : Nat) (w : Width) (bound : Nat) :
    Implementation (simple k w bound) (List Nat) :=
  (packedImpl k w).guard (Below (bound + 1)) (Below (bound + 1)) (fun _ _ => Iff.rfl)

/-- Range-check before subtracting in the unsigned field representation. -/
def signedImpl (k : Nat) (w : Width) (a b : Nat)
    (cap : a + b < 2 ^ w.bits) (small : a + b < Field.q) :
    Implementation (signed k w a b cap) (List Nat) where
  represent := List.map Field.reprZ
  encode xs := (simpleImpl k w (a+b)).encode (xs.map (Field.sub b))
  decode bs := ((simpleImpl k w (a+b)).decode bs).map (List.map (Field.sub b))
  encode_eq xs hx := by
    have eq : (xs.map Field.reprZ).map (Field.sub b) = xs.map (offset b) :=
      CryptoAutomation.Sequence.map_eq (fun x h => (Field.offset_exact small (hx.2 x h)).2.2.2)
    rw [eq]
    have hval : (simple k w (a+b)).valid (xs.map (offset b)) := by
      have h : (simple k w (a+b)).decode
          ((signed k w a b cap).encode xs) =
          some (xs.map (offset b)) := by
        have hr := (signed k w a b cap).roundtrip hx
        change ((simple k w (a+b)).decode _).map (List.map (unoffset b)) = some xs at hr
        obtain ⟨ds, hd, eq⟩ := Option.map_eq_some_iff.mp hr
        have inv : (ds.map (unoffset b)).map (offset b) = ds := by
          map_step y hy
          unfold offset unoffset
          omega
        have hback : xs.map (offset b) = ds := by rw [← eq, inv]
        rw [hback]
        exact hd
      exact (((simple k w (a+b)).exact _ _).mp h).1
    exact (simpleImpl k w (a+b)).encode_eq _ hval
  decode_eq bs := by
    rw [(simpleImpl k w (a+b)).decode_eq]
    let c := simple k w (a+b)
    change ((c.decode bs).map id).map (List.map (Field.sub b)) =
      ((c.decode bs).map (List.map (unoffset b))).map (List.map Field.reprZ)
    cases hd : c.decode bs with
    | none => rfl
    | some ds =>
      have hv := ((c.exact bs ds).mp hd).1
      simp only [Option.map_some, id]
      apply congrArg some
      symm
      map_step x hx
      exact (Field.unoffset_exact small (Nat.le_of_lt_succ (hv.2 x hx))).symm

abbrev ExpandedFields := Bytes × Bytes × Bytes × List Nat × List Nat × List Nat

variable (s : Level)

def publicKey : Implementation s.publicKey PublicKey :=
  (Implementation.same (Codec.raw 32)).pair (simpleImpl s.params.k .d10 1023)

def secretVector (k : Nat) : Implementation (s.secretVector k) (List Nat) :=
  signedImpl k s.params.etaWidth s.params.eta s.params.eta
    (by cases s <;> decide) (by cases s <;> decide)

def expandedKey : Implementation s.expandedKey ExpandedFields :=
  (Implementation.same (Codec.raw 32)).pair <|
  (Implementation.same (Codec.raw 32)).pair <|
  (Implementation.same (Codec.raw 64)).pair <|
  (secretVector s s.params.l).pair <| (secretVector s s.params.k).pair <|
  signedImpl s.params.k .d13 4095 4096 (by decide) (by decide)

def w1 : Implementation s.w1 (List Nat) :=
  simpleImpl s.params.k s.params.wWidth s.params.wMax

/-- Expose the separately verified signature parser through the same interface. -/
def signature : Implementation s.rustSignature Fields where
  represent := toFields
  encode := encode s
  decode := decode s
  encode_eq _ hx := encode_exact s hx.1
  decode_eq := decode_exact s

theorem expanded_decode (bs : Bytes) :
    (expandedKey s).decode bs =
    (s.expandedKey.decode bs).map fun (rho, key, tr, s1, s2, t0) =>
      (rho, key, tr, s1.map Field.reprZ, s2.map Field.reprZ, t0.map Field.reprZ) :=
  (expandedKey s).decode_eq bs

theorem public_decode (bs : Bytes) :
    (publicKey s).decode bs = s.publicKey.decode bs := by
  rw [(publicKey s).decode_eq]
  exact congrFun Option.map_id (s.publicKey.decode bs)

theorem w1_decode (bs : Bytes) : (w1 s).decode bs = s.w1.decode bs := by
  rw [(w1 s).decode_eq]
  exact congrFun Option.map_id (s.w1.decode bs)

theorem expanded_canonical {bs : Bytes} {key : ExpandedFields}
    (h : (expandedKey s).decode bs = some key) : (expandedKey s).encode key = bs :=
  (expandedKey s).canonical h

end MlDsa.Rust
