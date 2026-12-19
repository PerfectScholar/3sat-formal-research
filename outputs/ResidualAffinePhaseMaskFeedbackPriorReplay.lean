import ResidualAffinePhaseMaskFeedbackControls

/-! Replay the pre-feedback entry through its named intermediate queries. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open CanonicalResidual.PinSummary.ExteriorScope
open PairHalf

set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

private def narrowed (b : Bool) : Query :=
  ((input true b).1,ImplicationAbsorption.Controls.rail 40 41 42 true ++ target b)

private def priorResidual (b : Bool) : Query :=
  (List.replicate 16 (⟨[],false⟩ : Eqn) ++ (input true b).1,starter true ++ target b)

private theorem narrowed_exact (b : Bool) : MinimumClause.normalize (input true b) = narrowed b := by
  cases b <;> decide +kernel

private theorem narrowed_absorbs (b : Bool) : ImplicationAbsorption.compress (narrowed b) = first b := by
  cases b <;> decide +kernel

private theorem prior_original_step (b : Bool) : Saturation.step (input true b) = priorResidual b := by
  cases b <;> decide +kernel

private theorem saturate_fixed {q : Query} (no : Saturation.advance q = none) : Saturation.close q = q := by
  have stable := (Saturation.step_fixed q).mpr ((Saturation.advance_none q).mp no)
  rw [Saturation.close,(Saturation.tick_rounds _ _).1,Function.iterate_fixed stable]

private theorem saturate_after_first {q r : Query} (enough : 1 ≤ q.2.length) (changed : Saturation.step q = r)
    (no : Saturation.advance r = none) : Saturation.close q = r := by
  have stable := (Saturation.step_fixed r).mpr ((Saturation.advance_none r).mp no)
  rw [Saturation.close,(Saturation.tick_rounds _ _).1,← Nat.sub_add_cancel enough,Function.iterate_add_apply,
    Function.iterate_one,changed,Function.iterate_fixed stable]

private theorem old_closed_narrowed (b : Bool) : Saturation.close (narrowed b) = narrowed b := by
  apply saturate_fixed
  cases b <;> decide +kernel

private theorem old_closed_first (b : Bool) : Saturation.close (first b) = first b := by
  apply saturate_fixed
  cases b <;> decide +kernel

private theorem old_closed_original (b : Bool) : Saturation.close (input true b) = priorResidual b := by
  refine saturate_after_first (q := input true b) ?_ (prior_original_step b) ?_
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel

private theorem skipped_graph (q : Query) (wide : ∀ r ∈ q.2, r.length ≥ 3) : ImplicationAbsorption.compress q = q := by
  apply compress_eq_of_body
  let oracle := GuardImplicationTable.build (ImplicationAbsorption.frame q)
  have absent (r : Row) (hr : r ∈ q.2) : ImplicationAbsorption.mark oracle r = none := by
    have size := wide r hr
    rcases r with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> first | rfl | simp at size
  change (ImplicationAbsorption.convert (oracle,q.2)).2 = q.2
  have same : ImplicationAbsorption.tag (oracle,q.2) = q.2.map (fun r => (r,none)) := by
    apply List.map_congr_left
    intro r hr
    rw [absent r hr]
  rw [ImplicationAbsorption.convert,same]
  simp [RankOneClosure.pending,List.filter_map,List.map_map,Function.comp_def]

private theorem declined_original (b : Bool) : ImplicationAbsorption.solve (input true b) = none := by
  have graph := skipped_graph (input true b) (fun r hr => (raw_is_ternary true b r hr).ge)
  have declined : PlaneWords.solve (priorResidual b) = none := by cases b <;> decide +kernel
  simp [ImplicationAbsorption.solve,graph,Saturation.solve,old_closed_original,declined]

private theorem declined_narrowed (b : Bool) : ImplicationAbsorption.solve (narrowed b) = none := by
  have firstMiss : PlaneWords.solve (first b) = none := by cases b <;> decide +kernel
  have narrowMiss : PlaneWords.solve (narrowed b) = none := by cases b <;> decide +kernel
  simp [ImplicationAbsorption.solve,narrowed_absorbs,Saturation.solve,old_closed_first,old_closed_narrowed,
    firstMiss,narrowMiss]

theorem prior_declines (b : Bool) : MinimumClause.solveCNF (raw true b) = none := by
  change MinimumClause.solve (input true b) = none
  simp [MinimumClause.solve,narrowed_exact,declined_narrowed,declined_original]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback.Controls
