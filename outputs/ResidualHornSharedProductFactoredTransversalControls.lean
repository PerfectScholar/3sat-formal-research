import ResidualHornSharedProductFactoredTransversalFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Joint)

set_option maxRecDepth 19000
set_option maxHeartbeats 3200000

private def positive : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def allSigns : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

theorem fixed_sat_control : Fixed (encode positive) ∧ Joint (encode positive) ∧
    (encode positive).1.length = 5 ∧ (encode positive).2.length = 2 := by
  have width : ∀ c ∈ positive,c.length = 3 := by simp [positive]
  have sat : positive.Satisfiable := ⟨fun _ => true,rfl⟩
  exact ⟨encode_fixed _,(encode_exact width).mpr sat,by decide +kernel,by decide +kernel⟩

theorem fixed_unsat_control : Fixed (encode allSigns) ∧
    (encode allSigns).1.Satisfiable ∧ XORSAT.Satisfiable (encode allSigns).2 ∧
    ¬ Joint (encode allSigns) := by
  have width : ∀ c ∈ allSigns,c.length = 3 := by simp [allSigns]
  refine ⟨encode_fixed _,⟨_,zero_ordinary _⟩,⟨_,one_affine _⟩,fun joint => ?_⟩
  obtain ⟨a,ha⟩ := (encode_exact width).mp joint
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [allSigns,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2] at ha

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal
