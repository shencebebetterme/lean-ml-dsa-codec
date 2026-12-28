import MlDsa.HintAudit

/-!
The 512 successful edits in each one-byte sweep can be predicted without
enumerating a single signature. The argument works for arbitrary numbers
of empty rows and padding slots. We count edits, excluding the unchanged byte.
-/
namespace MlDsa.Neighborhood
open Hint

def indices (p : Nat) : Bytes := 7 :: 7 :: List.replicate (p+1) 0
def boundaries (r : Nat) : Bytes := 1 :: 2 :: List.replicate (r+1) 2

private theorem step (start stop : Nat) (idx rest : Bytes) :
    (parse start idx (stop :: rest)).isSome ↔
      start ≤ stop ∧ stop - start ≤ idx.length ∧ (idx.take (stop - start)).Pairwise (· < ·) ∧
      (parse stop (idx.drop (stop-start)) rest).isSome := by
  rw [parse]
  split <;> simp_all <;> grind

private theorem empties (idx : Bytes) (n : Nat) :
    (parse 2 idx (List.replicate n 2)).isSome ↔ idx = List.replicate idx.length 0 := by
  induction n with
  | zero => simp [parse]
  | succ n ih => simp [List.replicate_succ, step, ih]

private theorem singletons (a b : Nat) (idx : Bytes) (n : Nat) :
    (parse 0 (a :: b :: idx) (1 :: 2 :: List.replicate n 2)).isSome ↔
      idx = List.replicate idx.length 0 := by
  simp [step, empties]

private theorem change_index {p r i x : Nat} (hi : i < (indices p).length)
    (diff : x ≠ (indices p)[i]) :
    (parse 0 ((indices p).set i x) (boundaries r)).isSome ↔ i < 2 := by
  match i with
  | 0 | 1 => simp [indices, boundaries, singletons]
  | j+2 =>
    have hj : j < (List.replicate (p+1) 0).length := by
      simp [indices] at hi
      simpa using hi
    have hx : x ≠ 0 := by simpa [indices] using diff
    have ne : (List.replicate (p+1) 0).set j x ≠ List.replicate (p+1) 0 := by
      intro eq
      have hm := List.mem_set hj x
      rw [eq] at hm
      exact hx (List.mem_replicate.mp hm).2
    simp [indices, boundaries, singletons, ne]

private theorem last_cut (p x : Nat) :
    (parse 2 (List.replicate (p+1) 0) [x]).isSome ↔ x = 2 ∨ x = 3 := by
  rw [step]
  match x with
  | 0 | 1 | 2 | 3 => simp [parse, List.replicate_succ]
  | n+4 =>
    by_cases hp : p = 0
    · subst p
      simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      simp [List.replicate_succ, List.pairwise_cons]

private theorem change_tail (p n j x : Nat) (hj : j < n) (diff : x ≠ 2) :
    (parse 2 (List.replicate (p+1) 0) ((List.replicate n 2).set j x)).isSome ↔
      j + 1 = n ∧ x = 3 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ (a := 2)]
    cases j with
    | succ j => simp [step, ih j (by omega)]
    | zero =>
      cases n with
      | zero => simp [last_cut, diff]
      | succ n =>
        rw [List.set_cons_zero, List.replicate_succ (a := 2), step, step]
        omega

private theorem change_cut {p r i x : Nat} (hi : i < (boundaries r).length)
    (diff : x ≠ (boundaries r)[i]) :
    (parse 0 (indices p) ((boundaries r).set i x)).isSome ↔
      (i = 1 ∧ x = 1) ∨ (i+1 = r+3 ∧ x = 3) := by
  match i with
  | 0 =>
    have h : x ≠ 1 := diff
    match x with
    | 0 => simp [indices, boundaries, step, List.pairwise_cons]
    | 1 => contradiction
    | a+2 => simp [indices, boundaries, step, List.pairwise_cons]
  | 1 =>
    have h : x ≠ 2 := diff
    by_cases he : x = 1
    · subst x
      unfold boundaries
      rw [List.replicate_succ]
      simp [indices, step, empties]
    · unfold boundaries
      rw [List.replicate_succ, List.set_cons_succ, List.set_cons_zero, step, step, step]
      omega
  | j+2 =>
    have hj : j < r+1 := by simpa [boundaries] using hi
    have h : x ≠ 2 := by simpa [boundaries] using diff
    simp [indices, boundaries, step, change_tail p (r+1) j x hj h]

private theorem preserves {n i x : Nat} {xs : Bytes} (h : Fits 256 n xs) (hx : x < 256) :
    Fits 256 n (xs.set i x) := by
  refine ⟨by rw [List.length_set, h.1], fun a ha => ?_⟩
  rcases List.mem_or_eq_of_mem_set ha with hm | rfl
  · exact h.2 _ hm
  · exact hx

private theorem decode_parts (s : Level) {idx ends : Bytes} (hi : Fits 256 s.params.cap idx)
    (he : Fits 256 s.params.k ends) : s.hint.decode (idx ++ ends) = parse 0 idx ends := by
  let c := (Codec.raw s.params.cap).pair (Codec.raw s.params.k)
  change ((c.decode (c.encode (idx, ends))).bind fun p => parse 0 p.1 p.2) = _
  rw [c.roundtrip (x := (idx, ends)) ⟨hi, he⟩]
  rfl

def base (s : Level) : Bytes :=
  indices (s.params.cap-3) ++ boundaries (s.params.k-3)

private theorem fit (s : Level) :
    Fits 256 s.params.cap (indices (s.params.cap-3)) ∧
    Fits 256 s.params.k (boundaries (s.params.k-3)) := by
  have h : 3 ≤ s.params.cap ∧ 3 ≤ s.params.k := by cases s <;> decide
  simp [Fits, Below, indices, boundaries]
  omega

/-- The only acceptable cut edits move the second singleton down by one
row or consume one padding zero as a new singleton in the final row. -/
theorem accepts_iff (s : Level) {i x : Nat} (hi : i < (base s).length) (hx : x < 256)
    (diff : x ≠ (base s)[i]) :
    (s.hint.decode ((base s).set i x)).isSome ↔
      i < 2 ∨ (i = s.params.cap+1 ∧ x = 1) ∨ (i+1 = s.params.cap+s.params.k ∧ x = 3) := by
  have h : 3 ≤ s.params.cap ∧ 3 ≤ s.params.k := by cases s <;> decide
  obtain ⟨idx, ends⟩ := fit s
  unfold base at hi diff ⊢
  rw [List.length_append] at hi
  by_cases left : i < (indices (s.params.cap-3)).length
  · rw [List.getElem_append_left left] at diff
    rw [List.set_append_left _ _ left, decode_parts s (preserves idx hx) ends,
      change_index left diff]
    rw [idx.1] at left
    omega
  · rw [List.getElem_append_right (Nat.le_of_not_gt left)] at diff
    rw [List.set_append_right _ _ (Nat.le_of_not_gt left), decode_parts s idx (preserves ends hx),
      change_cut (by omega) diff]
    rw [idx.1] at left ⊢
    omega

private def alternatives (i : Nat) : List (Nat × Nat) :=
  ((List.range 256).erase 7).map (i, ·)

/-- A list of position/value pairs, not a Boolean truth table. -/
def edits (s : Level) : List (Nat × Nat) :=
  alternatives 0 ++ alternatives 1 ++ [(s.params.cap+1, 1), (s.params.cap+s.params.k-1, 3)]

private theorem member (s : Level) (i x : Nat) :
    (i, x) ∈ edits s ↔
      (i < 2 ∧ x < 256 ∧ x ≠ 7) ∨
      (i = s.params.cap+1 ∧ x = 1) ∨ (i+1 = s.params.cap+s.params.k ∧ x = 3) := by
  have h : 3 ≤ s.params.cap := by cases s <;> decide
  simp [edits, alternatives, List.nodup_range.mem_erase_iff]
  omega

private theorem alternatives_nodup (i : Nat) : (alternatives i).Nodup := by
  rw [alternatives, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_range.erase 7).imp fun h he => h (congrArg Prod.snd he)

theorem count (s : Level) : (edits s).length = 512 ∧ (edits s).Nodup := by
  have h : 3 ≤ s.params.cap ∧ 3 ≤ s.params.k := by cases s <;> decide
  constructor
  · have size : ((List.range 256).erase 7).length = 255 := by
      rw [List.length_erase_of_mem (List.mem_range.mpr (by decide)), List.length_range]
    simp [edits, alternatives, size]
  · have first : (alternatives 0 ++ alternatives 1).Nodup := by
      rw [List.nodup_append]
      refine ⟨alternatives_nodup _, alternatives_nodup _, ?_⟩
      simp [alternatives]
    rw [edits, List.nodup_append]
    refine ⟨first, by simp, ?_⟩
    simp [alternatives] <;> omega

/-- The list is exhaustive for every genuine one-byte edit. -/
theorem complete (s : Level) {i x : Nat} (hi : i < (base s).length) (hx : x < 256)
    (diff : x ≠ (base s)[i]) :
    (s.hint.decode ((base s).set i x)).isSome ↔ (i, x) ∈ edits s := by
  rw [accepts_iff s hi hx diff, member]
  have : i < 2 → x ≠ 7 := by
    intro h
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl <;> exact diff
  omega

/-- Every listed edit changes a byte. There are no out-of-range positions,
out-of-range values, or unchanged baselines hidden in the count. -/
theorem exact_edits (s : Level) (i x : Nat) :
    (i, x) ∈ edits s ↔ ∃ hi : i < (base s).length,
      x < 256 ∧ x ≠ (base s)[i] ∧ (s.hint.decode ((base s).set i x)).isSome := by
  constructor
  · intro hm
    have hp := (member ..).mp hm
    have h : 3 ≤ s.params.cap ∧ 3 ≤ s.params.k := by cases s <;> decide
    have len : (base s).length = s.params.cap + s.params.k := by cases s <;> rfl
    have hi : i < (base s).length := by omega
    have hx : x < 256 := by omega
    have diff : x ≠ (base s)[i] := by
      rcases hp with ⟨hb, _, he⟩ | ⟨rfl, rfl⟩ | ⟨hb, rfl⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> exact he
      · cases s <;> exact (by decide : (1 : Nat) ≠ 2)
      · have : i = s.params.cap + s.params.k - 1 := by omega
        subst i
        cases s <;> exact (by decide : (3 : Nat) ≠ 2)
    exact ⟨hi, hx, diff, (complete s hi hx diff).mpr hm⟩
  · rintro ⟨hi, hx, diff, ok⟩
    exact (complete s hi hx diff).mp ok

/-- Lift the exact edit list to any valid signature prefix. -/
theorem signature_edits (s : Level) {c z zs : Bytes} (i x : Nat)
    (hc : Fits 256 s.params.challenge c) (hz : Fits 256 (Rust.zBytes s) z)
    (parsed : Rust.decodeZ s z = some zs) (bound : Rust.Bounded s zs) :
    (i, x) ∈ edits s ↔ ∃ hi : i < (base s).length,
      x < 256 ∧ x ≠ (base s)[i] ∧ (Rust.decode s (c ++ (z ++ (base s).set i x))).isSome := by
  have eq : (RustHint.diagnose s.params.k s.params.cap ((base s).set i x)).toOption =
      s.hint.decode ((base s).set i x) :=
    RustHint.unpack_eq _ _ (by cases s <;> decide) _
  simp only [exact_edits, Rust.hint_suffix s hc hz parsed bound, eq]

end MlDsa.Neighborhood
