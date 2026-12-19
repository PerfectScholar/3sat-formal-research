import ResidualNAEQuadraticCliqueFiveClosureNative
open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
open CanonicalResidual.NAE.QuadraticStar
private def paired (r : Clause Nat) : CNF Nat := [r,r.map flipLiteral]
private def mix (a b : List Nat) : CNF Nat :=
  (pairs a).flatMap (fun p => b.flatMap fun z => paired [(p.1,true),(p.2,true),(z,true)])
private def formula (n m : Nat) : CNF Nat :=
  let a := List.range n
  let b := (List.range m).map (n+·)
  mix a b ++ mix b a
private def probe (n m : Nat) : IO Unit := do
  let f := formula n m
  let some e := compile f | IO.println "no compile"
  IO.println (s!"case {n},{m} target {e.1} edges {e.2.length}")
  (← IO.getStdout).flush
  IO.println (s!"base {repr (Recover.PairBoundary.run f.length e)}")
  (← IO.getStdout).flush
  IO.println (s!"triple {repr (Recover.TripleBoundary.run f.length e)}")
  (← IO.getStdout).flush
  let c := Recover.FiveBoundary.Closure.close f.length e
  IO.println (s!"closed {c.1} edges {c.2.length} answer {repr (Recover.PairBoundary.run f.length c)}")
  (← IO.getStdout).flush
def main : IO Unit := do
  probe 5 5
  probe 6 6