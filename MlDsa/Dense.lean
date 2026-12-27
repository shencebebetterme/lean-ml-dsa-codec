import MlDsa.Hint

/-! Relate a list of support indices to RustCrypto's 256 Boolean flags per row. -/
namespace MlDsa.Hint

abbrev Flags := Fin 256 → Bool

def mark (r : List Nat) : Flags := fun i => decide (i.val ∈ r)

def scan (f : Flags) : List Nat :=
  (List.range 256).filter fun i => if h : i < 256 then f ⟨i, h⟩ else false

theorem mark_scan (f : Flags) : mark (scan f) = f := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [mark, scan, i.isLt]

private theorem support_unique {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (h : ∀ i, i ∈ xs ↔ i ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (h y).mpr (by simp); contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have := (h x).mp (by simp); contradiction
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hy
      have eq : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with h₁ | h₁
        · exact h₁
        rcases List.mem_cons.mp ((h y).mpr (by simp)) with h₂ | h₂
        · exact h₂.symm
        · have := hx _ h₂
          have := hy _ h₁
          omega
      subst y
      congr 1
      apply ih hxs hys
      intro i
      by_cases he : i = x
      · subst i
        exact ⟨fun h => absurd (hx _ h) (Nat.lt_irrefl _),
          fun h => absurd (hy _ h) (Nat.lt_irrefl _)⟩
      · simpa [he] using h i

theorem scan_mark {r : List Nat} (hr : Below 256 r) (hs : r.Pairwise (· < ·)) :
    scan (mark r) = r := by
  apply support_unique (List.pairwise_lt_range.filter _) hs
  intro i
  by_cases h : i < 256
  · simp [mark, h]
  · have : i ∉ r := fun hi => h (hr i hi)
    simp [h, this]

theorem dense_canonical {k cap : Nat} (hc : cap < 256) {bs : Bytes} {rows : Rows}
    (h : (codec k cap hc).decode bs = some rows) :
    (codec k cap hc).encode ((rows.map mark).map scan) = bs := by
  obtain ⟨hv, he⟩ := ((codec k cap hc).exact _ _).mp h
  suffices (rows.map mark).map scan = rows by rw [this]; exact he
  rw [List.map_map]
  apply List.map_congr_left (g := id) (l := rows) _ |>.trans (List.map_id _)
  intro r hr
  exact scan_mark (fun i hi => hv.2.2.1 i (List.mem_flatten.mpr ⟨r, hr, hi⟩))
    (hv.2.2.2 _ hr)

end MlDsa.Hint
