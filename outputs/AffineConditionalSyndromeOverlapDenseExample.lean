import AffineConditionalSyndromeOverlapDenseNative
import AffineConditionalSyndromeJointDenseExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.Logic.PL

def cycleCNF : CNF Nat :=
  [[(0,true),(1,true)],[(1,true),(2,true)],[(2,true),(3,true)],[(3,true),(0,true)]]

def cycleState : Instance := RePair.close (RePair.staged cycleCNF)

theorem cycle_exact_boundary :
    let xs := normalized cycleState.1.length cycleState.2
    cycleState.2.length = 4 ∧ expense xs = 2 ^ rankTotal xs ∧
      recognizes cycleState.1.length cycleState.2 = false ∧
      recognizesOverlap cycleState.1.length cycleState.2 = true := by
  decide +kernel

theorem cycle_without_table :
    probeCap 0 cycleCNF = none ∧ probeOverlapCap 0 cycleCNF = some true := by
  decide +kernel

def seven : Options :=
  [[false,false,false],[false,false,true],[false,true,false],[false,true,true],
   [true,false,false],[true,false,true],[true,true,false]]

def overOne : Instance := ([true,true,true],[half,half,seven])

theorem strict_above_one :
    let xs := normalized overOne.1.length overOne.2
    rankTotal xs = 9 ∧ expense xs = 576 ∧ credit xs (0,1) = 128 ∧
    recognizes overOne.1.length overOne.2 = false ∧ askOverlap overOne = some true := by
  decide +kernel

theorem equality_hole_stays_outside_certificate :
    recognizesOverlap boundaryCase.1.length boundaryCase.2 = false ∧
    askOverlap boundaryCase = none := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
