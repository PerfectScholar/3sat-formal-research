import ResidualPhaseBinarySubstitution

namespace CanonicalResidual.ProjectionWidth.BinarySubstitution

open Cslib.Logic.PL

private def fork : CNF Nat :=
  [[(8,true),(0,false)],[(7,true),(8,false)],[(0,true),(1,true)],[(6,false),(8,false)],
    [(1,false),(9,true)],[(9,false),(5,true)]]

theorem contracts_fork :
    RelayReorder.pick fork = none ∧ pick fork = some ((8,true),(0,false)) ∧
    advance fork = [[(7,true),(0,false)],[(0,true),(1,true)],[(6,false),(0,false)],
      [(1,false),(9,true)],[(9,false),(5,true)]] := by
  decide +kernel

private def oneLong : CNF Nat := [[(0,true),(256,true)],[(0,false),(4,true)]]
private def twoLong : CNF Nat := oneLong ++ [[(0,false),(5,true)]]

theorem exact_budget_distinguishes_fanout :
    valid oneLong ((0,true),(256,true)) = true ∧ valid twoLong ((0,true),(256,true)) = true ∧
    admissible oneLong ((0,true),(256,true)) = true ∧ admissible twoLong ((0,true),(256,true)) = false := by
  decide +kernel

private def uncovered : CNF Nat := [[(0,true),(1,true)],[(0,true)],[(0,false)]]

theorem uncovered_polarity_is_essential :
    valid uncovered ((0,true),(1,true)) = false ∧
    ¬ uncovered.Satisfiable ∧ (output uncovered ((0,true),(1,true))).Satisfiable := by
  refine ⟨by decide +kernel,?_,?_⟩
  · rintro ⟨a,model⟩
    have held := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by decide +kernel)
    have negated := (CNF.eval_eq_true_iff ..).mp model [(0,false)] (by decide +kernel)
    cases h : a 0 <;> simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · exact ⟨fun _ => true,by decide +kernel⟩

end CanonicalResidual.ProjectionWidth.BinarySubstitution

#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.contracts_fork
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.exact_budget_distinguishes_fanout
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.uncovered_polarity_is_essential
