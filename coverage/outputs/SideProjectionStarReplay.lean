import SideProjectionStarNative
import SideProjectionStarGrowth

namespace CanonicalResidual.Coverage.SideProjectionStar

open Cslib.Logic.PL
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

theorem two_row_control :
    recognizes Scope407DoubleDecline.witness = true ∧
    SideProjection.solveCNF Scope407DoubleDecline.witness = some true := by
  constructor <;> decide +kernel

theorem six_row_control :
    recognizes (extendWitness 4) = true ∧ SideProjection.solveCNF (extendWitness 4) = some true := by
  constructor <;> decide +kernel

/-- Each center option blocks the entire leaf. This also exercises the negative answer. -/
def fullyBlocked : CNF Nat :=
  SideProjection.source ([(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)], [[0,1,2]], [[3,4]])

theorem no_control :
    recognizes fullyBlocked = true ∧ SideProjection.tryCNF fullyBlocked = some false ∧
    SideProjection.solveCNF fullyBlocked = some false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end CanonicalResidual.Coverage.SideProjectionStar

#print axioms CanonicalResidual.Coverage.SideProjectionStar.two_row_control
#print axioms CanonicalResidual.Coverage.SideProjectionStar.six_row_control
#print axioms CanonicalResidual.Coverage.SideProjectionStar.no_control

