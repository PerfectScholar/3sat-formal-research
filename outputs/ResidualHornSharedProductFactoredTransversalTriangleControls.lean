import ResidualHornSharedProductFactoredTransversalTriangleFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Joint)

set_option maxRecDepth 19000
set_option maxHeartbeats 2900000

private def positive : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def allSigns : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private theorem width {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∀ c ∈ f,c.length = 3 :=
  fun c hc => (shape c hc).1

theorem fixed_sat_control :
    Fixed (encode positive) ∧
    (encode positive).1.length = 6 ∧ Joint (encode positive) ∧
    Fans.solve (positive,graph positive) = none := by
  have shape : positive.IsExactThreeDistinct := by decide +kernel
  have on : positive.Satisfiable := ⟨fun _ => true,rfl⟩
  exact ⟨encode_fixed shape,rfl,(encode_exact (width shape)).mpr on,fan_solver_declines shape⟩

theorem fixed_unsat_control :
    Fixed (encode allSigns) ∧
    (encode allSigns).1.Satisfiable ∧ XORSAT.Satisfiable (encode allSigns).2 ∧
    ¬ Joint (encode allSigns) ∧ Fans.solve (allSigns,graph allSigns) = none := by
  have shape : allSigns.IsExactThreeDistinct := by decide +kernel
  have ordinary : (encode allSigns).1.eval (fun _ => false) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hc
    rfl
  refine ⟨encode_fixed shape,⟨_,ordinary⟩,⟨_,one_affine allSigns⟩,?_,fan_solver_declines shape⟩
  intro sat
  obtain ⟨a,on⟩ := (encode_exact (width shape)).mp sat
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [allSigns,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2] at on

private def fourRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],
   [(1,false),(5,true),(6,true)],[(2,false),(7,true),(8,true)]]

theorem three_compatible_choices_can_block_fourth :
    ¬ Fans.Adj (graph fourRows) 6 9 ∧ ¬ Fans.Adj (graph fourRows) 6 12 ∧
    ¬ Fans.Adj (graph fourRows) 9 12 ∧
    ∀ j < 3, Fans.Adj (graph fourRows) 6 (slot 1 j) ∨
      Fans.Adj (graph fourRows) 9 (slot 1 j) ∨ Fans.Adj (graph fourRows) 12 (slot 1 j) := by
  have no69 : ¬ ((6,9) ∈ graph fourRows ∨ (9,6) ∈ graph fourRows) := by decide +kernel
  have no612 : ¬ ((6,12) ∈ graph fourRows ∨ (12,6) ∈ graph fourRows) := by decide +kernel
  have no912 : ¬ ((9,12) ∈ graph fourRows ∨ (12,9) ∈ graph fourRows) := by decide +kernel
  have h03 : (6,3) ∈ graph fourRows := by decide +kernel
  have h14 : (9,4) ∈ graph fourRows := by decide +kernel
  have h25 : (12,5) ∈ graph fourRows := by decide +kernel
  refine ⟨no69,no612,no912,fun j small => ?_⟩
  have pos : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases pos with rfl | rfl | rfl
  · exact .inl (.inl h03)
  · exact .inr (.inl (.inl h14))
  · exact .inr (.inr (.inl h25))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle
