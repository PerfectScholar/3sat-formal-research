import ResidualImplicationSyndromeScaffoldTriangleRefold
import ResidualImplicationSyndromeScaffoldTriangleCellReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold.Replay

open Cslib.Logic.PL
open Barrier (Triple render)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

private def relabel (v : Nat) : Nat := 910000000007 + 53*v

private def shuffled (f : CNF Nat) : CNF Nat := (f.relabel relabel).reverse

private def portNames (t : Triple) : Triple := (port t.1,port t.2.1,port t.2.2)

def verify : IO Unit := do
  let positive := shuffled (render (expand TriangleCell.Replay.positive))
  let negative := shuffled (render (expand TriangleCell.Replay.tetrahedron))
  let some afterPositive := rawFold positive
    | throw (IO.userError "The SAT expansion did not refold")
  let some afterNegative := rawFold negative
    | throw (IO.userError "The UNSAT expansion did not refold")
  let posTarget := (render (TriangleCell.Replay.positive.map portNames)).relabel relabel
  let negTarget := (render (TriangleCell.Replay.tetrahedron.map portNames)).relabel relabel
  let same (f g : CNF Nat) := f.all g.contains && g.all f.contains
  let shape := (positive.length,afterPositive.length,negative.length,afterNegative.length)
  let wide := (positive.distinctVars.length,afterPositive.distinctVars.length,
    negative.distinctVars.length,afterNegative.distinctVars.length)
  let terminal := decideCNF 0 0 negative
  let refused := (rawFold ([(relabel (edge 0 0),true)] :: positive)).isNone
  if shape != (98,14,196,28) || wide != (23,5,40,4) ||
      !same afterPositive posTarget || !same afterNegative negTarget ||
      !Counting.reject afterNegative || terminal != some false || !refused then
    throw (IO.userError s!"Refold checks failed: {repr (shape,wide,terminal,refused)}")
  IO.println s!"Clause totals: {repr shape}"
  IO.println s!"Variable totals: {repr wide}"
  IO.println s!"UNSAT entry: {repr terminal}; extra raw clause refused: {repr refused}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold.Replay
