import MlDsa

open MlDsa

private def describe (bs : Bytes) : String :=
  match RustHint.diagnose 4 80 bs with
  | .ok rows => s!"accepted rows {rows}"
  | .error (.rowOrder row) => s!"rejected at row {row}"
  | .error _ => "another rejection"

private def h := Neighborhood.base .dsa44

#eval describe h
#eval describe (h.set 80 2)
#eval describe (h.set 81 1)
#eval describe (h.set 83 3)

#guard describe h == "accepted rows [[7], [7], [], []]"
#guard describe (h.set 80 2) == "rejected at row 0"
#guard describe (h.set 81 1) == "accepted rows [[7], [], [7], []]"
#guard describe (h.set 83 3) == "accepted rows [[7], [7], [], [0]]"

#check Neighborhood.signature_edits
#check Neighborhood.count
