import ResidualScopeGuardWitnessPropagationPrivateSplitBarrier

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Examples

open Cslib.Logic.PL

def allEight : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(2,true)],[(0,false),(1,true),(2,false)],
   [(0,false),(1,false),(2,true)],[(0,false),(1,false),(2,false)]]

def oneSignFlip : CNF Nat := [(0,true),(1,true),(2,false)] :: allEight.drop 1

private theorem eight_shape : DistinctThree allEight := by
  simp [DistinctThree,allEight]

private theorem flip_shape : DistinctThree oneSignFlip := by
  simp [DistinctThree,oneSignFlip,allEight]

theorem all_eight_unsat : ¬ allEight.Satisfiable := by
  rintro ⟨a,model⟩
  let row : Clause Nat := [(0,!a 0),(1,!a 1),(2,!a 2)]
  have used : row ∈ allEight := by
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> simp [row,allEight,x,y,z]
  have yes := (CNF.eval_eq_true_iff ..).mp model row used
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [row,Clause.eval_cons,Clause.eval_nil,x,y,z] at yes

theorem one_sign_flip_sat : oneSignFlip.Satisfiable := ⟨fun _ => false,by decide +kernel⟩

theorem matched_stalls : PairDenials.run (encode allEight) = none ∧
    PairDenials.run (encode oneSignFlip) = none ∧
    PairDenials.consequences (board allEight,PairDenials.catalog (board allEight)) = [] ∧
    PairDenials.consequences (board oneSignFlip,PairDenials.catalog (board oneSignFlip)) = [] ∧
    ¬ (encode allEight).1.Satisfiable ∧ (encode oneSignFlip).1.Satisfiable := by
  refine ⟨run_declines eight_shape (by decide +kernel),run_declines flip_shape (by decide +kernel),
    consequences_empty eight_shape,consequences_empty flip_shape,?_,?_⟩
  · exact fun h => all_eight_unsat ((encode_sat allEight).mp h)
  · exact (encode_sat oneSignFlip).mpr one_sign_flip_sat

theorem one_split_replay : PairDenials.run (encode [[(0,true),(1,false),(2,true)]]) = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Examples
