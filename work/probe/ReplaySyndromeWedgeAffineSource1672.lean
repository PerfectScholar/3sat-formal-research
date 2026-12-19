import ResidualLinearPacketSyndromeWedgeAffineSource

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def adjoining : CNF Nat :=
  CNF.ExactOneGadget.forceFalseClauses 0 1 2 3 ++ [[(0,true),(4,true),(5,true)]]

def standalone : CNF Nat := [[(0,true),(4,true),(5,true)]]

theorem two_rounds_release_the_adjoining_row :
    let start := fromPositive adjoining
    let first := step start
    let second := step first
    start.2.2.length = 4 ∧ first.2.2 = [(0,4,5)] ∧ second.2.2 = [] ∧
      decideClosed second = some true ∧ solve (fromPositive standalone) = none := by
  decide +kernel

private def trace : Nat → State → List (Nat × Nat) × State
  | 0,s => ([],s)
  | n+1,s =>
    let next := step s
    let counts := (next.2.2.length,next.2.1.length)
    if counts.1 == s.2.2.length then ([counts],next)
    else
      let rest := trace n next
      (counts :: rest.1,rest.2)

#eval
  let start := fromPositive (SourceSeeds.intermediate standalone)
  let run := trace (start.2.2.length+1) start
  ((start.2.2.length,start.2.1.length) :: run.1,decideClosed run.2)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.Replay
