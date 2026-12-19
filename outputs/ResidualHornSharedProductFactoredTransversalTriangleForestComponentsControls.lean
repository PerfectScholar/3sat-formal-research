import ResidualHornSharedProductFactoredTransversalTriangleForestComponents
import ResidualHornSharedProductFactoredTransversalTriangleFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

private def leftCycle : CNF Nat :=
  [[(1,true),(3,false),(7,true)],[(1,false),(2,true),(8,true)],[(2,false),(3,true),(9,true)]]

private def rightCycle (polarity : Bool) : CNF Nat :=
  [[(4,true),(6,false),(7,polarity)],[(4,false),(5,true),(10,true)],[(5,false),(6,true),(11,true)]]

private def pairedCycles (polarity : Bool) : CNF Nat := leftCycle ++ rightCycle polarity

theorem same_sign_overlap_allows_independent_cuts :
    Schedule.solve (pairedCycles true) = none ∧
    (parts (pairedCycles true)).length = 3 ∧
    answers (pairedCycles true) = [some true,some true,some true] ∧
    solve (pairedCycles true) = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem opposite_sign_bridge_keeps_both_cycles_unresolved :
    (parts (pairedCycles false)).length = 2 ∧ solve (pairedCycles false) = none ∧
      (pairedCycles false).Satisfiable :=
  ⟨rfl,rfl,fun _ => true,rfl⟩

theorem both_polarity_cases_are_grouped_fixed :
    Triangle.Fixed (encode (pairedCycles true)) ∧
      Triangle.Fixed (encode (pairedCycles false)) :=
  ⟨Triangle.encode_fixed (by decide +kernel),Triangle.encode_fixed (by decide +kernel)⟩

private def clique : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(4,true),(5,true)],
   [(2,false),(4,false),(6,true)],[(3,false),(5,false),(6,false)]]

private def unsatCycle : CNF Nat :=
  [[(20,true),(20,true),(20,true)],[(20,false),(20,false),(21,true)],[(20,false),(20,false),(21,false)]]

private def mixed : CNF Nat := clique ++ unsatCycle

theorem rejected_piece_decides_despite_unresolved_piece :
    none ∈ answers mixed ∧ some false ∈ answers mixed ∧ solve mixed = some false := by
  exact ⟨by decide,by decide,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components
