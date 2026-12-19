import ResidualChainResourceMatchingOrder
import ResidualChainResourceMatchingNative
import ResidualChainMatchingControls

namespace CanonicalResidual.ChainMatching.Resources.Controls

open Cslib.Logic.PL
open CanonicalResidual.ChainMatching.Controls (changed_order changed_order_boundary one_missing missing_pair_changes_answer)

set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

theorem rotated_chain_detected : attempt changed_order (demands changed_order) = some false := by
  decide +kernel

theorem rotated_chain_rejected :
    ChainMatching.reject changed_order = false ∧ solve changed_order = some false := by
  have hit : reject changed_order = true := beq_iff_eq.mpr rotated_chain_detected
  exact ⟨changed_order_boundary.2,by simp [solve,hit]⟩

theorem swapped_menu_same_verdict :
    attempt changed_order [[9,8],[25,24],[41,40]] =
      attempt changed_order [[9,8],[24,25],[41,40]] := by
  apply attempt_reorder
  exact .cons (.refl _) (.cons (.swap ..) (.cons (.refl _) .nil))

theorem omitted_collision_is_not_a_class :
    attempt one_missing (demands one_missing) = none ∧ one_missing.Satisfiable := by
  have abandoned := inconsistent_classes_decline (f := one_missing) (ds := demands one_missing)
    (i := 0) (j := 2) (k := 1) (x := 8) (y := 40) (z := 24)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨abandoned,missing_pair_changes_answer.2.2.2⟩

private def twoDemands : CNF Nat :=
  [[(0,true)],[(2,false)],[(0,false),(1,true),(2,true)],
   [(3,true)],[(5,false)],[(3,false),(4,true),(5,true)]]

private def extra : CNF Nat :=
  [[(80,true),(81,true)],[(80,true),(81,false)],
   [(80,false),(81,true)],[(80,false),(81,false)]]

def withResidual : CNF Nat := twoDemands ++ extra

theorem projected_matching_can_miss_raw_conflict :
    attempt withResidual (demands withResidual) = some true ∧ ¬ withResidual.Satisfiable := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,yes⟩
  let r : Clause Nat := [(80,!a 80),(81,!a 81)]
  have used : r ∈ withResidual := by
    apply List.mem_append_right
    cases h : a 80 <;> cases h' : a 81 <;> simp [r,extra,h,h']
  have wrong : r.eval a = false := by
    cases h : a 80 <;> cases h' : a 81 <;> simp [r,Clause.eval_cons,Literal.eval,h,h']
  exact Bool.false_ne_true (wrong.symm.trans ((CNF.eval_eq_true_iff ..).mp yes r used))

end CanonicalResidual.ChainMatching.Resources.Controls
