import MlDsa.Rust

/-!
Safety conditions for the slices and dense flag writes in the model of
`Hint::bit_unpack`. These conditions precede the strict-order test. A bad
row later in the input does not make a previous access safe by vacuity.
-/
namespace MlDsa.RustHint

/-- Even the rows after the first rejection have valid slice and flag bounds. -/
def InBounds (idx : Bytes) (k row start : Nat) : Bytes → Prop
  | [] => True
  | stop :: rest =>
    row < k ∧ start ≤ stop ∧ stop ≤ idx.length ∧
    Below 256 (Source.HintCode.window idx start stop) ∧
    InBounds idx k (row+1) stop rest

theorem ready_bounds {idx ends : Bytes} {k row start : Nat}
    (bytes : Below 256 idx) (size : row + ends.length = k) (h : Ready start idx ends) :
    InBounds idx k row start ends := by
  induction ends generalizing row start with
  | nil => trivial
  | cons stop rest ih =>
    obtain ⟨h₁, h₂, hr⟩ := (ready_cons ..).mp h
    rw [List.length_cons] at size
    refine ⟨by omega, h₁, h₂, ?_, ih (by omega) hr⟩
    intro i hi
    exact bytes i (List.mem_of_mem_drop (List.mem_of_mem_take hi))

/-- After splitting the fixed-size buffer, `max().expect(…)` has a cut.
If the short-circuit guard reaches the padding read, the suffix exists.
If the loop runs, all subscripts fit, even if it eventually returns `None`. -/
theorem access_bounds (s : Level) {bs idx ends : Bytes}
    (split : ((Codec.raw s.params.cap).pair (Codec.raw s.params.k)).decode bs =
      some (idx, ends)) :
    ends ≠ [] ∧
    (Source.HintCode.tooLong (ends.foldl Nat.max 0) idx.length = false →
      ends.foldl Nat.max 0 ≤ idx.length) ∧
    (preflight idx ends = none → InBounds idx s.params.k 0 0 ends) := by
  have valid : Fits 256 s.params.cap idx ∧ Fits 256 s.params.k ends :=
    (((Codec.raw s.params.cap).pair (Codec.raw s.params.k)).exact _ _).mp split |>.1
  refine ⟨?_, ?_, fun h => ready_bounds valid.1.2 (by simpa using valid.2.1)
    ((preflight_ok ..).mp h)⟩
  · have h : 0 < s.params.k := by cases s <;> decide
    intro e
    have size := valid.2.1
    rw [e, List.length_nil] at size
    omega
  · simp [Source.tooLong_eq]

/-- Index of the first non-increasing row, specified with all-pairs order,
independent of the adjacent-window test in the implementation. -/
def FirstBad (idx : Bytes) (bad row start : Nat) : Bytes → Prop
  | [] => False
  | stop :: rest =>
    let r := (idx.drop start).take (stop - start)
    (row = bad ∧ ¬ r.Pairwise (· < ·)) ∨
    (r.Pairwise (· < ·) ∧ FirstBad idx bad (row+1) stop rest)

theorem first_bad_iff (idx ends : Bytes) (bad row start : Nat) :
    checkRows idx row start ends = .error (.rowOrder bad) ↔
      FirstBad idx bad row start ends := by
  induction ends generalizing row start with
  | nil => simp [checkRows, FirstBad]
  | cons stop rest ih =>
    simp only [checkRows, strict_iff, Source.HintCode.window, FirstBad]
    split
    next h =>
      simp only [h, not_true_eq_false, and_false, false_or, true_and, ← ih]
      cases checkRows idx (row+1) stop rest <;> simp
    next h => simp [h]

theorem rejects_iff (k cap : Nat) (hc : cap < 256) (bs : Bytes) :
    (∃ e, diagnose k cap bs = .error e) ↔
      ¬ ∃ rs, (Hint.codec k cap hc).valid rs ∧ (Hint.codec k cap hc).encode rs = bs := by
  rw [← Codec.rejects_iff, ← unpack_eq, unpack]
  cases diagnose k cap bs <;> simp [Except.toOption]

end MlDsa.RustHint

namespace MlDsa.Rust

/-- Once a challenge and a norm-checked response are fixed, the entire
decoder accepts exactly those suffixes accepted by the hint checker. -/
theorem hint_suffix (s : Level) {c z zs : Bytes}
    (hc : Fits 256 s.params.challenge c) (hz : Fits 256 (zBytes s) z)
    (parsed : decodeZ s z = some zs) (bound : Bounded s zs) (hint : Bytes) :
    (decode s (c ++ (z ++ hint))).isSome =
      (RustHint.diagnose s.params.k s.params.cap hint).toOption.isSome := by
  have takeC : (c ++ (z ++ hint)).take (Codec.raw s.params.challenge).size = c := by
    change List.take s.params.challenge _ = _
    rw [← hc.1, List.take_left]
  have dropC : (c ++ (z ++ hint)).drop (Codec.raw s.params.challenge).size = z ++ hint := by
    change List.drop s.params.challenge _ = _
    rw [← hc.1, List.drop_left]
  have readC : (Codec.raw s.params.challenge).decode c = some c :=
    (Codec.raw s.params.challenge).roundtrip hc
  have takeZ : (z ++ hint).take (zBytes s) = z := by rw [← hz.1, List.take_left]
  have dropZ : (z ++ hint).drop (zBytes s) = hint := by rw [← hz.1, List.drop_left]
  simp only [decode, takeC, dropC, readC, takeZ, dropZ, parsed, Option.bind_some,
    RustHint.decode, RustHint.unpack, ite_eq_left bound]
  cases (RustHint.diagnose s.params.k s.params.cap hint).toOption <;> rfl

end MlDsa.Rust
