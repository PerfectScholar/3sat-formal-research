import ResidualPhaseEnvelopesNative

/-! A certified regional exclusion skips an unresolved phase of a later region. -/
namespace CanonicalResidual.PhaseEnvelopes

open Cslib.Logic.PL
open ParallelProjection (Presentation)

private def left : TwoTerminal.Region := ((0,7),[8])
private def right : TwoTerminal.Region := ((0,1),[2,3,4,5,6])

private def equalRows : CNF Nat :=
  [[(0,false),(7,true),(8,true)],[(0,false),(7,true),(8,false)],
    [(0,true),(7,false),(8,true)],[(0,true),(7,false),(8,false)]]

private def guardedRows : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(0,false),(2,true)],[(1,false),(2,true)],[(2,false),(3,false)],
    [(2,true),(4,true),(3,true)],[(3,false),(5,true),(6,true)]]

private def exampleInput : Presentation :=
  ([(7,true)] :: [(1,false)] :: (equalRows ++ guardedRows),[left,right])

private def hard : Task := (right,(false,false))

private def afterLeft : State := ((tasks exampleInput).filter fun t => t.1 == left).foldl
  (advance exampleInput.1) (core exampleInput,[])

#guard ParallelProjection.openLayout exampleInput
#guard compatible (core exampleInput,[]) hard
#guard localAnswer exampleInput.1 hard = none
#guard !(compatible afterLeft hard)
#guard (run exampleInput).2.isEmpty
#guard solve exampleInput = some true

private def reversed : Presentation := (exampleInput.1,[right,left])

#guard (run reversed).2.length = 1
#guard solve reversed = some true

private def forcedUnknown : Presentation := ([(0,false)] :: [(1,false)] :: guardedRows,[right])

#guard solve forcedUnknown = none
#guard Cslib.Complexity.TwoSAT.solve (run forcedUnknown).1
#guard !(Cslib.Complexity.TwoSAT.solve (lower (run forcedUnknown)))
#guard solve ([(0,false)] :: [(7,true)] :: equalRows,[left]) = some false

end CanonicalResidual.PhaseEnvelopes
