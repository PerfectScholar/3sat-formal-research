import ResidualChainResourceMatchingCapacity
import ReplayChainResourceMatchingObstruction1623

namespace CanonicalResidual.ChainMatching.Resources.CapacityMatching.Tests

open Cslib.Logic.PL
open ObstructionTests (path menus onlyEnds native recovered)
open AffineEmptyThreeEncoding.OuterProjection.Tests (shuffled)

set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

def deficientMenus : Demands := menus ++ [[5],[6]]
def deficientTable : CNF Nat := path ++ [[(5,false),(6,false)]]
def oneWedge : CNF Nat := [[(1,false),(2,false)],[(2,false),(3,false)]]
def wedgeMenus : Demands := [[1],[2],[3]]

theorem alternating_covered : Resources.attempt path menus = none ∧ attempt path menus = some true := by
  decide +kernel

theorem hall_shortfall_covered :
    Resources.attempt deficientTable deficientMenus = none ∧ attempt deficientTable deficientMenus = some false := by
  decide +kernel

theorem three_rows_still_declined : attempt oneWedge wedgeMenus = none := by
  decide +kernel

#eval do
  let f := recovered path
  let raw := shuffled (AffineEmptyThreeEncoding.Padding.build (native path))
  let answers := (Lifting.inspect f,inspect f,solve raw,attempt deficientTable deficientMenus,attempt oneWedge wedgeMenus)
  IO.println s!"old inspection, new inspection, padded solver, deficient, three-row wedge: {repr answers}"
  if answers != (none,some true,some true,some false,none) then
    throw (IO.userError "Unexpected outcome for the capacity matching controls.")

end CanonicalResidual.ChainMatching.Resources.CapacityMatching.Tests
