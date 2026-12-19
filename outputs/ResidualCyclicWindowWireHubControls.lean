import ResidualCyclicWindowWireHub

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

private def gatedPair (phase invert : Bool) (arm : Nat) : Formula :=
  let x := 2*arm+1
  let y := 2*arm+2
  [[(0,phase),(x,false),(y,!invert)],[(0,phase),(x,true),(y,invert)]]

private def hubFamily (n : Nat) (conflict : Bool) : Formula :=
  let arms := List.range n
  (arms.flatMap (gatedPair true false)) ++ (arms.flatMap (gatedPair false true)) ++
    (if conflict then gatedPair true true 0 ++ gatedPair false false 0 else [])

private def test (conflict : Bool) : CopyQuery := presentForReduction (hubFamily 5 conflict)

theorem single_component_becomes_five :
    let f := wireQuotient (test false)
    let hub := ((f.headD []).headD (0,true)).1
    (pieces f).length = 1 ∧
      (pieces (f.restrict hub false)).length = 5 ∧
      (pieces (f.restrict hub true)).length = 5 := by decide +kernel

theorem wireHubFrontier_accepts_connected :
    wireFrontier 0 (test false) = none ∧
      factoredFrontier 0 (wireQuotient (test false)) = none ∧
      wireHubFrontier 0 (test false) = some true := by decide

theorem wireHubFrontier_rejects_both_phases :
    wireFrontier 0 (test true) = none ∧
      factoredFrontier 0 (wireQuotient (test true)) = none ∧
      wireHubFrontier 0 (test true) = some false := by decide

#print axioms single_component_becomes_five
#print axioms wireHubFrontier_accepts_connected
#print axioms wireHubFrontier_rejects_both_phases

end CanonicalResidual.SettledCutBarriers.CyclicWindow
