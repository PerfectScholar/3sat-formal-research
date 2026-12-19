import ResidualHornSharedProductFactoredTransversalTriangleForestCycle

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000

private def satCycle : CNF Nat :=
  [[(1,true),(3,false),(4,true)],[(1,false),(2,true),(5,true)],[(2,false),(3,true),(6,true)]]

private def unsatCycle : CNF Nat :=
  [[(1,true),(1,true),(1,true)],[(1,false),(1,false),(2,true)],[(1,false),(1,false),(2,false)]]

private def pairPlan : Plan := [(0,none),(2,some 3),(3,none)]

theorem one_cut_distinguishes_cycle_verdicts :
    sourceSchedule satCycle (candidates satCycle) = none ∧
    sourceSchedule unsatCycle (candidates unsatCycle) = none ∧
    findPivot satCycle = some (1,pairPlan) ∧ findPivot unsatCycle = some (1,pairPlan) ∧
    solve satCycle = some true ∧ solve unsatCycle = some false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def clique : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(4,true),(5,true)],
   [(2,false),(4,false),(6,true)],[(3,false),(5,false),(6,false)]]

theorem one_cut_leaves_satisfiable_clique_unresolved : solve clique = none ∧ clique.Satisfiable :=
  ⟨rfl,fun v => (v == 1) || (v == 4) || (v == 6),rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule
