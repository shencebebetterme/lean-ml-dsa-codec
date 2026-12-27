import MlDsa

/-! Streaming differential checker. Each line includes wire bytes and the actual
field values returned by the pinned Rust dependency. -/

open MlDsa

private def csv (s : String) : IO (List Nat) := do
  (s.splitOn ",").mapM fun field => do
    let some x := field.toNat? | throw (IO.userError "invalid unsigned field")
    return x

private def compareLists (label : String) (got want : List Nat) : IO Unit := do
  if got.length != want.length then
    throw (IO.userError s!"{label} length {got.length}, expected {want.length}")
  let mut index := 0
  for x in got, y in want do
    if x != y then
      throw (IO.userError s!"{label}[{index}] = {x}, expected {y}")
    index := index + 1

private def check {α : Type} (codec : Codec α) (flatten : α → List Nat)
    (label : String) (bs : Bytes) (expected : String) : IO Unit := do
  match codec.decode bs with
  | none =>
    unless expected == "reject" do throw (IO.userError s!"{label} unexpectedly rejected")
  | some x =>
    if expected == "reject" then throw (IO.userError s!"{label} unexpectedly accepted")
    compareLists (label ++ " coefficient") (flatten x) (← csv expected)
    compareLists (label ++ " byte") (codec.encode x) bs

private def checkLine (line : String) : IO (String × String × Bool) := do
  let [level, name, kind, wire, answer] := line.trimAscii.toString.splitOn " "
    | throw (IO.userError "expected five fields per record")
  let s : Level ← match level with
    | "44" => pure .dsa44
    | "65" => pure .dsa65
    | "87" => pure .dsa87
    | _ => throw (IO.userError "invalid parameter set")
  let bs ← csv wire
  let msg := s!"ML-DSA-{level} {name}/{kind}"
  match kind with
  | "pk" => check s.publicKey (fun (rho, t) => rho ++ t) msg bs answer
  | "sk" => check s.expandedKey (fun (rho, key, tr, a, b, t) =>
      rho ++ key ++ tr ++ (a ++ b ++ t).map Field.reprZ) msg bs answer
  | "w1" => check s.w1 id msg bs answer
  | "sig" =>
    check s.rustSignature (fun (c, z, rows) =>
      c ++ z.map Field.reprZ ++ rows.flatMap fun r => r.length :: r) msg bs answer
    let model := Rust.decode s bs
    unless model == (s.rustSignature.decode bs).map Rust.toFields do
      throw (IO.userError s!"{msg} word model disagrees with signed specification")
    if let some fields := model then compareLists (msg ++ " word") (Rust.encode s fields) bs
  | _ => throw (IO.userError "unknown record type")
  return (level, kind, answer == "reject")

def main (args : List String) : IO Unit := do
  let full := args == ["--all"]
  unless full || args.isEmpty do throw (IO.userError "usage: compare [--all]")
  let input ← IO.getStdin
  let mut counts : Std.HashMap (String × String × Bool) Nat := {}
  let mut total := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let key ← checkLine line
    counts := counts.insert key (counts.getD key 0 + 1)
    total := total + 1
  for level in ["44", "65", "87"] do
    let keys := if full then 25 else 1
    let signatures := if full then 120 else 1
    for (kind, reject, wanted) in [("pk", false, keys), ("sk", false, keys), ("w1", false, keys),
          ("sig", false, signatures + 7), ("sig", true, 9)] do
      let got := counts.getD (level, kind, reject) 0
      unless got == wanted do
        throw (IO.userError s!"{level}/{kind} reject={reject} got {got}, expected {wanted}")
  IO.println s!"Matched {total} RustCrypto records across ML-DSA-44/65/87."
