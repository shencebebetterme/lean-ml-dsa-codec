import MlDsa.Dense
import MlDsa.Source.Refinement

/-!
RustCrypto checks cuts and trailing padding up front, then compares adjacent
indices and sets individual flags in each row. The independent sparse parser
consumes one prefix at a time. This file relates the two control flows.
-/
namespace MlDsa.RustHint
open Hint

def ordered (r : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: ys => r x y && ordered r y ys

def strict : List Nat → Bool
  | [] => true
  | x :: xs => ordered Source.HintCode.rowOK x xs

theorem adjacent (x : Nat) (xs : List Nat) :
    ordered (fun a b => decide (a < b)) x xs = true ↔ (x :: xs).Pairwise (· < ·) := by
  induction xs generalizing x with
  | nil => simp [ordered]
  | cons y ys ih =>
    rw [ordered, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons (a := x)]
    constructor
    · rintro ⟨xy, hy⟩
      refine ⟨?_, hy⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact xy
      · exact Nat.lt_trans xy ((List.pairwise_cons.mp hy).1 _ hi)
    · exact fun h => ⟨h.1 y (by simp), h.2⟩

theorem strict_iff (xs : List Nat) : strict xs = true ↔ xs.Pairwise (· < ·) := by
  cases xs with
  | nil => simp [strict]
  | cons x xs =>
    have h : Source.HintCode.rowOK = fun a b => decide (a < b) :=
      funext fun a => funext (Source.rowOK_eq a)
    rw [strict, h]
    exact adjacent x xs

theorem max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl Nat.max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih _)

theorem max_zero (xs : List Nat) (a : Nat) :
    xs.foldl Nat.max a = 0 ↔ a = 0 ∧ ∀ i ∈ xs, i = 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h : Nat.max a x = 0 ↔ a = 0 ∧ x = 0 := by
      change max a x = 0 ↔ _
      omega
    simp only [List.foldl_cons, ih, h, List.forall_mem_cons, and_assoc]

/-- The initial start is zero. In the induction it represents the maximum
of the prefix of cuts that has already passed the monotonicity test. -/
abbrev Ready (start : Nat) (idx ends : Bytes) : Prop :=
  ordered (fun a b => decide (a ≤ b)) start ends = true ∧
  ends.foldl Nat.max start ≤ idx.length ∧
  (idx.drop (ends.foldl Nat.max start)).foldl Nat.max 0 = 0

theorem ready_cons (i j : Nat) (idx ends : Bytes) :
    Ready i idx (j :: ends) ↔ i ≤ j ∧ j ≤ idx.length ∧ Ready j idx ends := by
  simp only [Ready, ordered, Bool.and_eq_true, decide_eq_true_eq, List.foldl_cons]
  by_cases h : i ≤ j
  · rw [show Nat.max i j = j from Nat.max_eq_right h]
    have := max_ge ends j
    grind
  · simp [h]

def slices (idx : Bytes) : Nat → Bytes → Option Rows
  | _, [] => some []
  | start, stop :: rest =>
    let row := (idx.drop start).take (stop-start)
    if strict row then (slices idx stop rest).map (row :: ·) else none

/-- Global preflight and absolute slice offsets agree with a consuming
parser, including every failure. -/
theorem slices_eq (idx ends : Bytes) (i : Nat) (hi : i ≤ idx.length) :
    (if Ready i idx ends then slices idx i ends else none) =
      parse i (idx.drop i) ends := by
  induction ends generalizing i with
  | nil =>
    have eq : Ready i idx [] ↔ idx.drop i = List.replicate (idx.drop i).length 0 := by
      simp [Ready, ordered, hi, max_zero, List.eq_replicate_iff]
    simp only [slices, parse, eq]
  | cons j js ih =>
    simp only [ready_cons, slices, parse, strict_iff, List.length_drop]
    by_cases cut : i ≤ j ∧ j ≤ idx.length
    · have ok : j - i ≤ idx.length - i := by omega
      have he : (idx.drop i).drop (j - i) = idx.drop j := by
        rw [List.drop_drop, show i + (j-i) = j by omega]
      rw [he, ← ih j cut.2]
      simp only [cut.1, cut.2, ok, true_and]
      split <;> split <;> rfl
    · have h : ¬ (i ≤ j ∧ j-i ≤ idx.length-i) := by omega
      simp only [← and_assoc, cut, h, false_and, ↓reduceIte]

abbrev Row := Vector Bool 256

def setIndex (row : Row) (i : Nat) := Source.HintCode.write row i

theorem written (idx : Bytes) (initial : Row) (i : Fin 256) :
    (idx.foldl setIndex initial)[i.val] =
      (initial[i.val] || decide (i.val ∈ idx)) := by
  induction idx generalizing initial with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, setIndex, Source.write_eq, Vector.getElem_setIfInBounds i.isLt]
    by_cases h : i.val = j
    · simp [h]
    · simp [h, Ne.symm h]

def flags (r : Bytes) : Flags :=
  let v := r.foldl setIndex (Vector.replicate 256 false)
  fun i => v[i.val]

theorem flags_eq (r : Bytes) : flags r = mark r := by
  funext i
  simp [flags, written, mark]

def materialize (rs : Rows) : Rows := (rs.map flags).map scan

theorem scan_rows {k cap : Nat} {rs : Rows} (h : Valid k cap rs) :
    materialize rs = rs := by
  unfold materialize
  map_step r hr
  rw [flags_eq]
  exact scan_mark (fun i hi => h.2.2.1 i (List.mem_flatten.mpr ⟨r, hr, hi⟩)) (h.2.2.2 _ hr)

/-- Diagnostics belong to this model. RustCrypto exposes only success or failure. -/
inductive Failure where
  | invalidBytes
  | descendingCuts
  | pastCapacity
  | nonzeroPadding
  | rowOrder (row : Nat)
  deriving Repr, DecidableEq

def cutWindows : Bytes → Bool
  | [] => true
  | x :: xs => ordered Source.HintCode.cutOK x xs

theorem cutWindows_eq (ends : Bytes) :
    cutWindows ends = ordered (fun a b => decide (a ≤ b)) 0 ends := by
  cases ends with
  | nil => rfl
  | cons x xs =>
    have h : Source.HintCode.cutOK = fun a b => decide (a ≤ b) :=
      funext fun a => funext (Source.cutOK_eq a)
    simp [cutWindows, ordered, h]

/-- The max-based slice is reached only after checking the capacity. -/
def preflight (idx ends : Bytes) : Option Failure :=
  let stop := ends.foldl Nat.max 0
  if !cutWindows ends then some .descendingCuts
  else if Source.HintCode.tooLong stop idx.length then some .pastCapacity
  else if Source.HintCode.nonzero ((idx.drop stop).foldl Nat.max 0) then some .nonzeroPadding
  else none

theorem preflight_ok (idx ends : Bytes) : preflight idx ends = none ↔ Ready 0 idx ends := by
  simp only [preflight, Ready, cutWindows_eq, Source.tooLong_eq, Source.nonzero_eq,
    decide_eq_true_eq]
  split <;> simp_all <;> split <;> simp_all <;> omega

def checkRows (idx : Bytes) (row start : Nat) : Bytes → Except Failure Rows
  | [] => .ok []
  | stop :: rest =>
    let r := Source.HintCode.window idx start stop
    if strict r then
      match checkRows idx (row+1) stop rest with
      | .ok rows => .ok (r :: rows)
      | .error e => .error e
    else .error (.rowOrder row)

theorem checkRows_eq (idx ends : Bytes) (row start : Nat) :
    (checkRows idx row start ends).toOption = slices idx start ends := by
  induction ends generalizing row start with
  | nil => rfl
  | cons stop rest ih =>
    rw [checkRows, slices, ← ih (row+1) stop]
    by_cases h : strict (Source.HintCode.window idx start stop) = true
    · rw [ite_eq_left h]
      unfold Source.HintCode.window at h
      rw [ite_eq_left h]
      cases checkRows idx (row+1) stop rest <;> rfl
    · rw [ite_eq_right h]
      unfold Source.HintCode.window at h
      rw [ite_eq_right h]
      rfl

def diagnose (k cap : Nat) (bs : Bytes) : Except Failure Rows :=
  match ((Codec.raw cap).pair (Codec.raw k)).decode bs with
  | none => .error .invalidBytes
  | some (idx, ends) =>
    match preflight idx ends with
    | some error => .error error
    | none => checkRows idx 0 0 ends

def unpack (k cap : Nat) (bs : Bytes) : Option Rows := (diagnose k cap bs).toOption

theorem unpack_eq (k cap : Nat) (hc : cap < 256) (bs : Bytes) :
    unpack k cap bs = (codec k cap hc).decode bs := by
  change _ = (((Codec.raw cap).pair (Codec.raw k)).decode bs).bind
    fun p => parse 0 p.1 p.2
  unfold unpack diagnose
  cases ((Codec.raw cap).pair (Codec.raw k)).decode bs with
  | none => rfl
  | some pair =>
    obtain ⟨idx, ends⟩ := pair
    have e := slices_eq idx ends 0 (Nat.zero_le _)
    simp only [List.drop_zero, ← preflight_ok] at e
    simp only [Option.bind_some, ← e]
    cases preflight idx ends with
    | none => simp only [↓reduceIte, checkRows_eq]
    | some err => simp [Except.toOption]

theorem writes_fit {k cap : Nat} (hc : cap < 256) {bs : Bytes} {rs : Rows}
    (h : unpack k cap bs = some rs) :
    ∀ r ∈ rs, ∀ i ∈ r, i < 256 := by
  rw [unpack_eq k cap hc] at h
  have valid := ((codec k cap hc).exact _ _).mp h |>.1
  exact fun r hr i hi => valid.2.2.1 i (List.mem_flatten.mpr ⟨r, hr, hi⟩)

def decode (k cap : Nat) (bs : Bytes) : Option Rows :=
  (unpack k cap bs).map materialize

theorem decode_eq (k cap : Nat) (hc : cap < 256) (bs : Bytes) :
    decode k cap bs = (codec k cap hc).decode bs := by
  rw [decode, unpack_eq k cap hc]
  cases h : (codec k cap hc).decode bs with
  | none => rfl
  | some rs => exact congrArg some (scan_rows (((codec k cap hc).exact _ _).mp h).1)

/-- Collect nonzero positions and record the running index after every row.
The byte buffer starts at zero, so the unused suffix has exactly this padding. -/
def packLoop (cap : Nat) : Bytes → Bytes → Rows → Bytes
  | idx, ends, [] => idx ++ List.replicate (cap-idx.length) 0 ++ ends
  | idx, ends, r :: rs =>
    let next := idx ++ r
    packLoop cap next (ends ++ [next.length]) rs

theorem packLoop_eq (cap : Nat) (idx ends : Bytes) (rs : Rows) :
    packLoop cap idx ends rs =
      (idx ++ rs.flatten) ++ List.replicate (cap - (idx ++ rs.flatten).length) 0 ++
        (ends ++ cuts idx.length rs) := by
  induction rs generalizing idx ends with
  | nil => simp [packLoop, cuts]
  | cons r rs ih =>
    rw [packLoop, ih]
    simp [List.append_assoc, cuts]

def encode (cap : Nat) (rs : Rows) := packLoop cap [] [] (materialize rs)

theorem encode_eq {k cap : Nat} (hc : cap < 256) {rs : Rows} (h : Valid k cap rs) :
    encode cap rs = (codec k cap hc).encode rs := by
  rw [encode, scan_rows h, packLoop_eq]
  rfl

end MlDsa.RustHint
