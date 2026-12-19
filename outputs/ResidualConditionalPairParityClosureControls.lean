import ResidualConditionalPairParityClosureNative
import ResidualConditionalPairParityTransferControls

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive (pinState_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open AffineClauseVolume (worlds)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 3300000
attribute [local irreducible] harvest

def recorded : Query :=
  ([ternaryRow 0 ((1,2),false)],AffineCertificate.rows (0,1,2,false))

private theorem visible_pin {q : Query} {u : Nat} {b : Bool} {a : Assignment}
    (fit : (Feedback.snapshot (slice q u b)).1.Holds a) : a u = b ∧ q.1.Holds a :=
  (pinState_holds q u b a).mp ((holds_append ..).mp fit).2

theorem already_present_is_harvested : ternaryRow 0 ((1,2),false) ∈ harvest recorded := by
  apply harvest_contains (q := recorded) (u := 0) (t := ((1,2),false))
    (by decide +kernel) (candidates_exact.mpr (by decide +kernel))
  refine Bool.and_eq_true_iff.mpr ⟨Feedback.known_exact.mpr ?_,Feedback.known_exact.mpr ?_⟩
  · intro a board
    have seen : (Feedback.snapshot (slice recorded 0 false)).1.Holds a := board
    obtain ⟨pin,old⟩ := visible_pin seen
    have relation := old (ternaryRow 0 ((1,2),false)) (List.mem_singleton_self _)
    change (parityRow ((1,2),false)).Holds a
    simpa [ternaryRow,parityRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,pin] using relation
  · intro a board
    have seen : (Feedback.snapshot (slice recorded 0 true)).1.Holds a := board
    obtain ⟨pin,old⟩ := visible_pin seen
    have relation := old (ternaryRow 0 ((1,2),false)) (List.mem_singleton_self _)
    change (parityRow ((1,2),true)).Holds a
    have pair : !(a 1 ^^ a 2) = false := by
      simpa [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,pin] using relation
    cases bit : (a 1 ^^ a 2)
    · simp [bit] at pair
    · simp [parityRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,bit]

theorem redundant_pass_stops : step recorded = recorded := by
  apply (step_fixed_iff recorded).mpr
  intro a base
  have row := base (ternaryRow 0 ((1,2),false)) (List.mem_singleton_self _)
  have body : recorded.2.eval a = true := (AffineCertificate.rows_equation a (0,1,2,false)).mpr row
  intro e belongs
  unfold harvest at belongs
  obtain ⟨u,_,offer⟩ := List.mem_flatMap.mp belongs
  exact fromAnchor_sound ⟨base,body⟩ e offer

theorem redundant_flag_set : advance (recorded,false) = (recorded,true) := by
  simp [advance,redundant_pass_stops]

theorem redundant_close_unchanged : fastClose recorded = recorded := by
  rw [fastClose_eq,close,Function.iterate_fixed redundant_pass_stops]

theorem masked_gate_refines : step Ternary.Controls.singleQuery ≠ Ternary.Controls.singleQuery := by
  intro fixed
  let separating : Assignment := fun v => v == 0
  have start : Ternary.Controls.singleQuery.1.Holds separating := by
    simp [Ternary.Controls.singleQuery,AffineSystem.Holds]
  have wrong := ((step_fixed_iff _).mp fixed) separating start _
    Ternary.Controls.oneGate_parity_learned
  simp [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,separating] at wrong

theorem masked_gate_refinement_live :
    XORSAT.Satisfiable (step Ternary.Controls.singleQuery).1 := by
  let a := Ternary.Controls.gateAssignment false false false
  have body : Ternary.Controls.oneGate.eval a = true := Ternary.Controls.gate_lift false false false rfl
  have model : AffineUnitPropagation.Holds Ternary.Controls.singleQuery a :=
    ⟨by simp [Ternary.Controls.singleQuery,AffineSystem.Holds],body⟩
  exact ⟨a,((step_exact _ a).mpr model).1⟩

theorem masked_gate_volume_drops :
    2 * (worlds (alphabet Ternary.Controls.singleQuery).toFinset
      (step Ternary.Controls.singleQuery).1).card ≤
      (worlds (alphabet Ternary.Controls.singleQuery).toFinset Ternary.Controls.singleQuery.1).card :=
  step_halves (input_scoped _) masked_gate_refines

private theorem odd_after_one_dead : ¬ XORSAT.Satisfiable (step (Ternary.Controls.circuitQuery true)).1 := by
  rintro ⟨a,board⟩
  exact Ternary.Controls.odd_circuit_chart_conflict ⟨a,(step_frame_exact _ a).mp board⟩

theorem odd_stops_after_one_change :
    fastClose (Ternary.Controls.circuitQuery true) = step (Ternary.Controls.circuitQuery true) := by
  rw [fastClose_eq]
  apply close_after_one
  apply (step_fixed_iff _).mpr
  intro a board
  exact (odd_after_one_dead ⟨a,board⟩).elim

theorem odd_closed_refuted : Closure.decide (Ternary.Controls.circuitQuery true) = some false := by
  apply decide_of_board_unsat
  rw [odd_stops_after_one_change]
  exact odd_after_one_dead

theorem even_closed_consistent :
    XORSAT.Satisfiable (fastClose (Ternary.Controls.circuitQuery false)).1 := by
  obtain ⟨a,model⟩ := Ternary.Controls.even_circuit_model
  have full : AffineUnitPropagation.Holds (Ternary.Controls.circuitQuery false) a :=
    ⟨by simp [Ternary.Controls.circuitQuery,AffineSystem.Holds],model⟩
  exact ⟨a,((fastClose_exact _ a).mpr full).1⟩

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure.Controls
