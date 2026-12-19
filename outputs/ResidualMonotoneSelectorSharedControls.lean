import ResidualMonotoneSelectorSharedNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared

open Cslib.Logic.PL

set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

private def repeatCommon : List Gated := (List.range 8).map fun i =>
  ((0,1),((100+2*i,101+2*i),(10+3*i,true),(11+3*i,false),(12+3*i,true)))

private def many : Query :=
  (([[0,1,2,3],[0,1,4,5]],repeatCommon ++
    [((2,3),((120,121),(50,true),(51,false),(52,true))),
      ((4,5),((122,123),(53,false),(54,true),(55,true)))]),[])

theorem record_shared_rows_once :
    valid many.1 = true ∧ ((jobs many).map List.length).sum = 18 ∧
      ((makePlan many).1.length,(makePlan many).2.1.length,
        (differences (makePlan many)).map List.length) = (8,2,[1,1]) := by
  decide +kernel

private def pairBank : Instance :=
  ([[0,1],[2,3]], [((0,1),((30,31),(10,true),(11,false),(12,true))),
    ((2,3),((32,33),(10,true),(13,true),(14,true)))])

private def coupled : Query := (pairBank,[(10,false),(31,false),(33,false)])

theorem equal_deltas_share_one_query :
    valid coupled.1 = true ∧ (makePlan coupled).2.2.length = 2 ∧
      (makePlan coupled).1 = [[(10,false)],[(31,false)],[(33,false)]] ∧
      differences (makePlan coupled) = [[[(10,true)]]] := by
  decide +kernel

theorem common_sat_and_delta_sat_do_not_compose :
    (makePlan coupled).1.Satisfiable ∧
      (∀ extra ∈ differences (makePlan coupled),extra.Satisfiable) ∧
      ¬ ∃ k ∈ (makePlan coupled).2.2,(merged (makePlan coupled) k).Satisfiable := by
  obtain ⟨_,_,core,unique⟩ := equal_deltas_share_one_query
  refine ⟨by rw [core]; exact ⟨fun _ => false,rfl⟩,?_,?_⟩
  · intro extra used
    rw [unique] at used
    rw [List.mem_singleton.mp used]
    exact ⟨fun _ => true,rfl⟩
  · rintro ⟨k,used,a,fit⟩
    have extra : select (makePlan coupled).2.1 k ∈ differences (makePlan coupled) :=
      (differences_exact ..).mpr ⟨k,used,rfl⟩
    rw [unique] at extra
    simp only [merged,core,List.mem_singleton.mp extra,CNF.eval_append,Bool.and_eq_true,
      CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_true,
      Literal.eval,beq_iff_eq] at fit
    exact Bool.false_ne_true (fit.1.1.symm.trans fit.2)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared
