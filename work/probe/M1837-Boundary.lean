import ResidualHornSharedProductFactoredTransversalTriangleDualParityNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)

private def tripleCoupled : Query :=
  ([⟨[0,1,2,3,4],true⟩,⟨[5,6,7,8,9],true⟩,⟨[10,11,12,13,14],true⟩],
    (List.range 5).map fun x => [(x,true),(x+5,true),(x+10,true)])

theorem triple_coupled_witness : AffineClauseVolume.Satisfiable tripleCoupled := by
  refine ⟨fun _ => true,?_,rfl⟩
  intro row used
  simp only [tripleCoupled,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

#guard (dualParitySurvival tripleCoupled).isNone
#eval dualParitySurvival tripleCoupled
#print axioms triple_coupled_witness

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
