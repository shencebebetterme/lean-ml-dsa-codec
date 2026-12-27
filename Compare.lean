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

private def check {α β : Type} [BEq β] {codec : Codec α} (impl : Implementation codec β)
    (flatten : β → List Nat)
    (label : String) (bs : Bytes) (expected : String) : IO Unit := do
  let spec := codec.decode bs
  let machine := impl.decode bs
  unless machine == spec.map impl.represent do
    throw (IO.userError s!"{label} word model disagrees with specification")
  if let some x := spec then compareLists (label ++ " spec byte") (codec.encode x) bs
  match machine with
  | none =>
    unless expected == "reject" do throw (IO.userError s!"{label} unexpectedly rejected")
  | some x =>
    if expected == "reject" then throw (IO.userError s!"{label} unexpectedly accepted")
    compareLists (label ++ " coefficient") (flatten x) (← csv expected)
    compareLists (label ++ " word byte") (impl.encode x) bs

private def checkLine (level name kind wire answer : String) : IO Unit := do
  let s : Level ← match level with
    | "44" => pure .dsa44
    | "65" => pure .dsa65
    | "87" => pure .dsa87
    | _ => throw (IO.userError "invalid parameter set")
  let bs ← csv wire
  unless bs.all (· < 256) do throw (IO.userError "wire contains a non-byte")
  let msg := s!"ML-DSA-{level} {name}/{kind}"
  match kind with
  | "pk" => check (Rust.publicKey s) (fun (rho, t) => rho ++ t) msg bs answer
  | "sk" => check (Rust.expandedKey s) (fun (rho, key, tr, a, b, t) =>
      rho ++ key ++ tr ++ a ++ b ++ t) msg bs answer
  | "w1" => check (Rust.w1 s) id msg bs answer
  | "sig" => check (Rust.signature s) (fun (c, z, rows) =>
      c ++ z ++ rows.flatMap fun r => r.length :: r) msg bs answer
  | _ => throw (IO.userError "unknown record type")

/-- Independent manifest of the pinned ACVP groups and named boundary cases.
Each label may appear exactly once with its specified acceptance outcome. -/
private def expected (full : Bool) : List (String × Bool) :=
  let accepted := ["positive-inside", "negative-inside", "empty", "zero-index",
    "two-endpoints", "same-index-next-row", "full"]
  let rejected := ["positive-equal", "negative-equal", "padding", "decreasing-cuts",
    "repeated-index", "reversed-row", "oversized-cut", "short", "long"]
  [("44",0), ("65",1), ("87",2)].flatMap fun (level, group) =>
    let keys := (List.range (if full then 25 else 1)).flatMap fun i =>
      ["pk", "sk", "w1"].map fun kind =>
        (s!"{level}/keyGen-{group*25+i+1}/{kind}", false)
    let signatures := (List.range (if full then 120 else 1)).map fun i =>
      (s!"{level}/sigGen-{(i/30)*90 + group*30 + i%30 + 1}/sig", false)
    keys ++ signatures ++ accepted.map (fun n => (s!"{level}/{n}/sig", false)) ++
      rejected.map (fun n => (s!"{level}/{n}/sig", true))

def main (args : List String) : IO Unit := do
  let full := args == ["--all"]
  unless full || args.isEmpty do throw (IO.userError "usage: compare [--all]")
  let input ← IO.getStdin
  let manifest := expected full
  let mut missing := Std.HashMap.ofList manifest
  unless missing.size == manifest.length do throw (IO.userError "duplicate manifest label")
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [level, name, kind, wire, answer] := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "expected five fields per record")
    let label := s!"{level}/{name}/{kind}"
    let some reject := missing[label]? | throw (IO.userError s!"unexpected or repeated {label}")
    unless (answer == "reject") == reject do throw (IO.userError s!"wrong outcome for {label}")
    checkLine level name kind wire answer
    missing := missing.erase label
  for (label, _) in manifest do
    if missing.contains label then throw (IO.userError s!"missing {label}")
  IO.println s!"Matched {manifest.length} RustCrypto records across ML-DSA-44/65/87."
