import ResidualSeedDomainClauseClosure

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.Controls

open Cslib.Logic.PL Cslib.Complexity

private def scaffold : CNF Nat :=
  [[(1,false),(0,true)],[(1,true),(0,true)],[(2,false),(4,true)],[(3,false),(4,true)]]

private def chained : CNF Nat :=
  scaffold ++ [[(0,false),(2,true),(3,true)],[(4,false),(5,true),(6,true)]]

private def afterFirst : CNF Nat :=
  scaffold ++ [[(2,true),(3,true)],[(4,false),(5,true),(6,true)]]

private def afterSecond : CNF Nat :=
  scaffold ++ [[(2,true),(3,true)],[(5,true),(6,true)]]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem fresh_binary_clause_unlocks_the_next_round :
    ImplicationCover.plan chained = none ∧
    stage chained = afterFirst ∧ narrow afterFirst = false ∧
    stage afterFirst = afterSecond ∧ normalize chained = afterSecond ∧ resolve chained = some true := by
  decide +kernel

private def no : CNF Nat := chained ++ [[(5,false)],[(6,false)]]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem empty_joint_choice_gets_a_negative_verdict :
    ImplicationCover.plan no = none ∧ resolve no = some false := by
  decide +kernel

private def coupled : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)]]

theorem two_wide_rows_can_require_joint_reasoning :
    stage coupled = coupled ∧ resolve coupled = none ∧
    ∀ a : Nat → Bool, coupled.eval a = CNF.eval a [[(0,true),(1,true)]] := by
  refine ⟨by decide +kernel,by decide +kernel,fun a => ?_⟩
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [coupled,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂]

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.Controls
