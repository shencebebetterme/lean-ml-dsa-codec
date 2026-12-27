import MlDsa.Codec

/-! FIPS 204 Algorithms 20 and 21, with rows represented by their sorted support.
Cuts are cumulative. Repeated cuts encode empty rows, and index 0 is meaningful
inside a row even though the unused tail is padded with zeroes. -/

namespace MlDsa.Hint

abbrev Rows := List (List Nat)
abbrev Strict (rows : Rows) : Prop := ∀ row ∈ rows, row.Pairwise (· < ·)

def cuts (start : Nat) : Rows → List Nat
  | [] => []
  | row :: rest => (start + row.length) :: cuts (start + row.length) rest

def fields (cap : Nat) (rows : Rows) : Bytes × Bytes :=
  (rows.flatten ++ List.replicate (cap - rows.flatten.length) 0, cuts 0 rows)

def Valid (k cap : Nat) (rows : Rows) : Prop :=
  rows.length = k ∧ rows.flatten.length ≤ cap ∧ Below 256 rows.flatten ∧ Strict rows

def parse (start : Nat) (idx : Bytes) : Bytes → Option Rows
  | [] => if idx = List.replicate idx.length 0 then some [] else none
  | stop :: rest =>
    let n := stop - start
    let row := idx.take n
    if start ≤ stop ∧ n ≤ idx.length ∧ row.Pairwise (· < ·) then
      (parse stop (idx.drop n) rest).map (row :: ·)
    else none

theorem cuts_fit (start : Nat) (rows : Rows) (h : start + rows.flatten.length < 256) :
    Fits 256 rows.length (cuts start rows) := by
  induction rows generalizing start with
  | nil => simp [cuts, Fits, Below]
  | cons r rs ih =>
    rw [List.flatten_cons, List.length_append] at h
    obtain ⟨hl, hb⟩ := ih (start + r.length) (by omega)
    refine ⟨by simp [cuts, hl], ?_⟩
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hm
    · omega
    · exact hb b hm

theorem parse_complete (start pad : Nat) (rows : Rows) (hs : Strict rows) :
    parse start (rows.flatten ++ List.replicate pad 0) (cuts start rows) = some rows := by
  induction rows generalizing start with
  | nil => simp [parse, cuts]
  | cons r rs ih =>
    have h := hs r (by simp)
    have step := ih (start + r.length) (fun row hr => hs row (by simp [hr]))
    simp [cuts, parse, h, step]

/-- A successful parse accounts for every index and every cut, including the
padding. The statement carries an arbitrary starting position for induction. -/
theorem parse_sound {start : Nat} {idx ends : Bytes} {rows : Rows}
    (h : parse start idx ends = some rows) :
    rows.length = ends.length ∧ Strict rows ∧
    ∃ pad, idx = rows.flatten ++ List.replicate pad 0 ∧ ends = cuts start rows := by
  induction ends generalizing start idx rows with
  | nil =>
    rw [parse] at h
    split at h
    next he =>
      cases Option.some.inj h
      exact ⟨rfl, by simp [Strict], _, he, rfl⟩
    next => contradiction
  | cons stop rest ih =>
    simp only [parse] at h
    split at h
    next hg =>
      obtain ⟨hle, hlen, hrow⟩ := hg
      obtain ⟨rs, hrec, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, hs, pad, hp, he⟩ := ih hrec
      have htake : start + (idx.take (stop - start)).length = stop := by
        rw [List.length_take, Nat.min_eq_left hlen]
        omega
      refine ⟨by simp [hl], ?_, pad, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hm
        · exact hrow
        · exact hs r hm
      · rw [List.flatten_cons, List.append_assoc, ← hp, List.take_append_drop]
      · rw [cuts, htake, he]
    next => contradiction

private def wire (k cap : Nat) := (Codec.raw cap).pair (Codec.raw k)

theorem fields_fit {k cap : Nat} (hc : cap < 256) {rows : Rows} (h : Valid k cap rows) :
    (wire k cap).valid (fields cap rows) := by
  obtain ⟨rfl, hw, hb, _⟩ := h
  refine ⟨⟨?_, ?_⟩, cuts_fit _ _ (by omega)⟩
  · simp only [fields, List.length_append, List.length_replicate]
    omega
  · intro b hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hb b hm
    · rw [(List.mem_replicate.mp hm).2]
      decide

/-- Exact recognition of the canonical sparse representation. -/
def codec (k cap : Nat) (hc : cap < 256) : Codec Rows where
  size := cap + k
  valid := Valid k cap
  encode rows := (wire k cap).encode (fields cap rows)
  decode bs := ((wire k cap).decode bs).bind fun p => parse 0 p.1 p.2
  fits rows h := (wire k cap).fits _ (fields_fit hc h)
  exact bs rows := by
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨idx, ends⟩, hw, hp⟩
      obtain ⟨hv, rfl⟩ := ((wire k cap).exact _ _).mp hw
      change Fits 256 cap idx ∧ Fits 256 k ends at hv
      obtain ⟨⟨hi, hb⟩, he, _⟩ := hv
      obtain ⟨hl, hs, pad, hu, hc'⟩ := parse_sound hp
      change idx = _ at hu
      change ends = _ at hc'
      rw [hu, List.length_append, List.length_replicate] at hi
      refine ⟨⟨hl.trans he, by omega, ?_, hs⟩, ?_⟩
      · intro x hx
        exact hb x (by rw [hu]; exact List.mem_append_left _ hx)
      · have eq : cap - rows.flatten.length = pad := by omega
        simp only [fields, eq, hu, hc']
    · rintro ⟨hv, rfl⟩
      exact ⟨_, (wire k cap).roundtrip (fields_fit hc hv),
        parse_complete 0 _ rows hv.2.2.2⟩

end MlDsa.Hint
