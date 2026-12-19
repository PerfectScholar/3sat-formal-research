import ResidualSeedAutarkyCompactRailAliasReady
import ResidualSeedAutarkyCompactRegionalReleaseControls

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias.Controls

open Cslib.Logic.PL
open Paired.RegionalProjection.Partial.Controls (naeAt)
open Paired.RegionalProjection.Release.Controls (tied)

set_option maxRecDepth 52000
set_option maxHeartbeats 35000000

def oppositeTied : CNF Nat := naeAt 0 ++ naeAt 3 ++
    [[(0,true),(3,true)],[(0,false),(3,false)],
     [(1,true),(4,true)],[(1,false),(4,false)],
     [(2,true),(5,true)],[(2,false),(5,false)]]


theorem tied_snapshot : admits (prepare tied) = true ∧ ready (prepare tied) = true ∧
    (frame tied).numVars = 12 ∧ (reduced (prepare tied).1 (prepare tied).2).numVars = 6 := by
  decide +kernel

theorem opposite_snapshot : admits (prepare oppositeTied) = true ∧ ready (prepare oppositeTied) = true ∧
    (frame oppositeTied).numVars = 12 ∧ (reduced (prepare oppositeTied).1 (prepare oppositeTied).2).numVars = 6 ∧
    rename (prepare oppositeTied).2 8 = 3 := by
  decide +kernel

#print axioms tied_snapshot
#print axioms opposite_snapshot

end CanonicalResidual.SeedAutarky.Compact.RailAlias.Controls
