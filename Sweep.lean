import MlDsa

/-! Compare every one-byte edit of three hint fixtures to RustCrypto's
full Signature parser. `Rust.hint_suffix` justifies reusing the same prefix.
Repeated baseline observations are checked but never counted as edits. -/

open MlDsa

private def requireTest (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def bytes (s : String) : IO Bytes := do
  (s.splitOn ",").mapM fun token => do
    let some n := token.toNat? | throw (IO.userError "bad byte")
    requireTest (n < 256) "out of range byte"
    return n

private structure Tally where
  accept : Nat := 0
  cuts : Nat := 0
  capacity : Nat := 0
  padding : Nat := 0
  order : Nat := 0

private def Tally.count (t : Tally) :=
  t.accept + t.cuts + t.capacity + t.padding + t.order

private def Tally.add (t : Tally) : Except RustHint.Failure Hint.Rows → IO Tally
  | .ok _ => pure { t with accept := t.accept + 1 }
  | .error .descendingCuts => pure { t with cuts := t.cuts + 1 }
  | .error .pastCapacity => pure { t with capacity := t.capacity + 1 }
  | .error .nonzeroPadding => pure { t with padding := t.padding + 1 }
  | .error (.rowOrder _) => pure { t with order := t.order + 1 }
  | .error .invalidBytes => throw (IO.userError "fixed-size edit changed the byte layout")

private def checkPrefix (s : Level) (level : String) (input : IO.FS.Stream) : IO Bytes := do
  let [l, "prefix", challenge, response, hint] := (← input.getLine).trimAscii.toString.splitOn " "
    | throw (IO.userError s!"missing {level} prefix")
  let c ← bytes challenge
  let z ← bytes response
  let h ← bytes hint
  requireTest (l == level && c.length == s.params.challenge && z.length == Rust.zBytes s)
    s!"bad {level} prefix"
  let some zs := Rust.decodeZ s z | throw (IO.userError "invalid response")
  requireTest (decide (Rust.Bounded s zs)) "response norm out of range"
  requireTest (h == Neighborhood.base s) "unexpected hint baseline"
  let bad := h.set s.params.cap 2
  requireTest ((Rust.decode s (c ++ (z ++ h))).isSome &&
    (Rust.decode s (c ++ (z ++ bad))).isNone) "full signature regression"
  match RustHint.diagnose s.params.k s.params.cap bad with
  | .error (.rowOrder 0) => pure ()
  | _ => throw (IO.userError "expected a duplicate in row 0")
  return h

private def sweep (s : Level) (level : String) (input : IO.FS.Stream) : IO Unit := do
  let h ← checkPrefix s level input
  let mut accepted := #[]
  let mut tally : Tally := {}
  for i in [:h.length], original in h do
    let [l, position, bits] := (← input.getLine).trimAscii.toString.splitOn " "
      | throw (IO.userError s!"missing decisions for {level}/{i}")
    requireTest (l == level && position == toString i) s!"expected position {level}/{i}"
    requireTest (bits.length == 256) s!"incomplete decisions for {level}/{i}"
    for j in [:256], answer in bits.toList do
      requireTest (answer == '0' || answer == '1') "invalid decision"
      let edit := h.set i j
      let result := RustHint.diagnose s.params.k s.params.cap edit
      let spec := s.hint.decode edit
      requireTest (result.toOption == spec) s!"hint models disagree at {level}/{i}/{j}"
      requireTest (spec.isSome == (answer == '1')) s!"Rust disagrees at {level}/{i}/{j}"
      if let some rows := spec then
        requireTest (s.hint.encode rows == edit) "non-canonical hint"
      if j != original then
        if spec.isSome then accepted := accepted.push (i, j)
        tally ← tally.add result
      else
        requireTest spec.isSome "baseline rejected"
  requireTest (accepted.toList == Neighborhood.edits s) "unexpected list of accepted edits"
  requireTest (tally.count == 255 * h.length) "missing edits"
  IO.println s!"{level} {tally.count} {tally.accept} {tally.cuts} {tally.capacity} {tally.padding} {tally.order}"

def main : IO Unit := do
  let input ← IO.getStdin
  IO.println "level edits accepted cuts capacity padding order"
  for (s, level) in [(Level.dsa44, "44"), (.dsa65, "65"), (.dsa87, "87")] do
    sweep s level input
  requireTest (← input.getLine).isEmpty "unexpected trailing records"
