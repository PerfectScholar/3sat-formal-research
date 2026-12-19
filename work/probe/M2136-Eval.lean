
import ResidualAffineDenialOrbitOrderedOverlapControls
import ResidualAffineCoverSlackClosureAgenda

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap.Controls
  (contained cycle partition)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

def rawCycle : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(0,false),(1,false),(2,false)],
   [(0,true),(1,true),(3,false)],[(0,true),(1,false),(3,false)],
   [(0,true),(1,false),(4,false)],[(0,false),(1,true),(4,false)],
   [(0,false),(1,true),(5,false)],[(0,false),(1,false),(5,false)]]

theorem rawCycle_width : ∀ c ∈ rawCycle, c.length = 3 := by simp [rawCycle]

/-- info: (some true, some true, some false, some true) -/
#guard_msgs in
#eval (cover ([],contained.2),cover ([],cycle.2),cover ([],partition.2),cover (rawCycle,[]))
