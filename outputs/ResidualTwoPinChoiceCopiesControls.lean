import ResidualTwoPinChoiceCopiesNative
import ResidualTwoPinChoiceRecoveryControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (decideRecovered recovered_decision_pair recovered_pair_after_reordering)
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl paired_source_answer)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine)

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

private def mixed : Sources := (sourceControl false,sourceControl true,sourceControl false)

private theorem isNarrow (b : Bool) : (sourceControl b).IsExactThreeDistinct := by
  cases b <;> decide +kernel

private theorem mixedShape : shaped mixed :=
  (source_shape_exact _).mpr ⟨isNarrow false,isNarrow true,isNarrow false⟩

private theorem decision_control (b : Bool) : decideSource (sourceControl b) = some b := by
  simpa only [decideRecovered,recovered_pair_after_reordering,Option.bind_some,decideSource] using
    recovered_decision_pair b

theorem mixed_sat_without_pair_extension :
    (compile mixed).Satisfiable ∧ ¬ PairExtends (compile mixed) := by
  constructor
  · exact (compile_sat_disjunction mixedShape).mpr (.inr (.inl ((paired_source_answer true).mpr rfl)))
  · intro spreads
    have impossible : (sourceControl false).Satisfiable := (compile_pairExtends mixedShape).mp spreads 0
    exact Bool.false_ne_true ((paired_source_answer false).mp impossible)

theorem mixed_reuses_one_negative : (jobs mixed).length = 2 := by
  decide +kernel

theorem mixed_recovered_after_reorder : decompose (compile mixed).reverse = some mixed :=
  decompose_reaches mixedShape (List.reverse_perm _)

theorem mixed_decided_after_reorder : solveCopies (compile mixed).reverse = some true := by
  have member : sourceControl true ∈ jobs mixed := (jobs_exact ..).mpr (.inr (.inl rfl))
  have yes : some true ∈ (jobs mixed).map decideSource :=
    List.mem_map.mpr ⟨_,member,decision_control true⟩
  simp only [solveCopies,mixed_recovered_after_reorder,Option.bind_some,solveSources,combine,
    List.contains_iff_mem.mpr yes,ite_true]

theorem three_left_selectors_conflict (f : Sources) (a : Nat → Bool)
    (off0 : a 0 = false) (off1 : a 1 = false) (off2 : a 2 = false) :
    (compile f).eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [compile_exact,CNF.eval_relabel] at yes
  obtain ⟨⟨i,left,_⟩,_⟩ := (network_exact f (a ∘ visit)).mp yes
  have index : visit (i,Slot.left) = i.val := by simp [visit,code]
  change a (visit (i,Slot.left)) = true at left
  rw [index] at left
  fin_cases i
  · exact Bool.false_ne_true (off0.symm.trans left)
  · exact Bool.false_ne_true (off1.symm.trans left)
  · exact Bool.false_ne_true (off2.symm.trans left)

theorem missing_activation_refused : decompose ((compile ([],[],[])).drop 1) = none := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies
