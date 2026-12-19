import ResidualColourPaletteBoundaryGateWitnessFeedbackBarrierLinear
import ResidualAffinePhaseMaskGramAlternationGuardedPairEnvelopeControls
import ResidualGuardedParityDelayedSyndromeConditionalFano

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE (fano)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem fano_simple : SimpleThree fano := by unfold SimpleThree; decide +kernel
theorem fano_signed_linear : SignedLinear fano := by unfold SignedLinear; decide +kernel
theorem fano_exterior : HasExteriorRow fano := by unfold HasExteriorRow; decide +kernel

theorem fano_feedback_none : Feedback.solve fano = none :=
  signed_linear_feedback_declines fano_simple fano_signed_linear fano_exterior

theorem fano_independent_none : ConditionalBinary.direct fano = none :=
  independent_declines (signed_linear_shape fano_simple fano_signed_linear fano_exterior)

theorem fano_affine_comparison :
    CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope.decide ([],fano) = some false :=
  CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope.Controls.fano_decided_at_two

def relaxedFano : CNF Nat := fano.drop 1

theorem relaxed_model : relaxedFano.Satisfiable := by
  refine ⟨fun v => Decidable.decide (4 ≤ v),?_⟩
  decide +kernel

theorem relaxed_feedback_none : Feedback.solve relaxedFano = none := by
  have simple : SimpleThree relaxedFano := by unfold SimpleThree; decide +kernel
  have linear : SignedLinear relaxedFano := by unfold SignedLinear; decide +kernel
  have exterior : HasExteriorRow relaxedFano := by unfold HasExteriorRow; decide +kernel
  exact signed_linear_feedback_declines simple linear exterior

theorem opposite_answers_same_decline :
    ¬ fano.Satisfiable ∧ relaxedFano.Satisfiable ∧ Feedback.solve fano = none ∧
      Feedback.solve relaxedFano = none :=
  ⟨FanoConditional.fano_unsat,relaxed_model,fano_feedback_none,relaxed_feedback_none⟩

def extraRow (i : Nat) : Clause Nat := [(1,true),(8+2*i,true),(9+2*i,true)]

def enlarged (n : Nat) : CNF Nat := fano ++ (List.range n).map extraRow

theorem enlarged_length (n : Nat) : (enlarged n).length = n + 14 := by
  simp [enlarged,show fano.length = 14 by rfl,Nat.add_comm]

private theorem fano_rows_bounded : ∀ r ∈ fano,∀ t ∈ r,t.1 < 8 := by
  decide +kernel

private theorem extra_labels {i : Nat} {t : Lit} (h : t ∈ extraRow i) :
    t.1 = 1 ∨ 8+2*i ≤ t.1 ∧ t.1 ≤ 9+2*i := by
  simp only [extraRow,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

private theorem extra_simple (i : Nat) : (extraRow i).length = 3 ∧ ((extraRow i).map Prod.fst).Nodup := by
  change 3 = 3 ∧ ([1,8+2*i,9+2*i] : List Nat).Nodup
  have a : 1 ≠ 8+2*i := by omega
  have b : 1 ≠ 9+2*i := by omega
  simp [List.nodup_cons,a,b]

private theorem enlarged_simple (n : Nat) : SimpleThree (enlarged n) := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · exact fano_simple r left
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp right
    exact extra_simple i

private theorem enlarged_linear (n : Nat) : SignedLinear (enlarged n) := by
  intro r hr s hs different pivot mr ms
  rcases List.mem_append.mp hr with oldR | newR <;> rcases List.mem_append.mp hs with oldS | newS
  · exact fano_signed_linear r oldR s oldS different pivot mr ms
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp newS
    have small := fano_rows_bounded r oldR pivot mr
    have pin : pivot.1 = 1 := (extra_labels ms).resolve_right (by omega)
    intro l hl t ht _ awayT
    have oldLabel := fano_rows_bounded r oldR l hl
    have newLabel := (extra_labels ht).resolve_left (fun eq => awayT (eq.trans pin.symm))
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp newR
    have small := fano_rows_bounded s oldS pivot ms
    have pin : pivot.1 = 1 := (extra_labels mr).resolve_right (by omega)
    intro l hl t ht awayL _
    have newLabel := (extra_labels hl).resolve_left (fun eq => awayL (eq.trans pin.symm))
    have oldLabel := fano_rows_bounded s oldS t ht
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp newR
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp newS
    have notSame : i ≠ j := fun e => different (congrArg extraRow e)
    have pin : pivot.1 = 1 := (extra_labels mr).resolve_right (fun m =>
      (extra_labels ms).elim (by omega) (by omega))
    intro l hl t ht awayL awayT
    have a := (extra_labels hl).resolve_left (fun eq => awayL (eq.trans pin.symm))
    have b := (extra_labels ht).resolve_left (fun eq => awayT (eq.trans pin.symm))
    omega

private theorem first_fano_row : [(1,true),(2,true),(3,true)] ∈ fano := by decide +kernel

private theorem enlarged_exterior (n : Nat) : HasExteriorRow (enlarged n) := by
  intro x live
  obtain ⟨row,used,sign,occurs⟩ := CNF.mem_vars.mp ((vertices_mem _ _).mp live)
  rcases List.mem_append.mp used with old | newRow
  · have present : x ∈ vertices fano := (vertices_mem _ _).mpr (CNF.mem_vars.mpr ⟨row,old,sign,occurs⟩)
    obtain ⟨r,hr,avoid⟩ := fano_exterior x present
    exact ⟨r,List.mem_append_left _ hr,avoid⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp newRow
    rcases extra_labels occurs with central | large
    · change x.1 = 1 at central
      have present : x ∈ vertices fano := (vertices_mem _ _).mpr (CNF.mem_vars.mpr
        ⟨_,first_fano_row,true,by simp [central]⟩)
      obtain ⟨r,hr,avoid⟩ := fano_exterior x present
      exact ⟨r,List.mem_append_left _ hr,avoid⟩
    · refine ⟨_,List.mem_append_left _ first_fano_row,?_⟩
      intro l mem eq
      have small := fano_rows_bounded _ first_fano_row l mem
      change 8+2*i ≤ x.1 ∧ x.1 ≤ 9+2*i at large
      omega

private theorem fano_touches_one : ∀ v ∈ fano.distinctVars,
    ∃ r ∈ fano, ∃ a ∈ r, ∃ b ∈ r,a.1 = 1 ∧ b.1 = v := by decide +kernel

theorem enlarged_touches_one (n : Nat) {v : Nat} (live : v ∈ (enlarged n).vars) :
    ∃ r ∈ enlarged n, ∃ a ∈ r, ∃ b ∈ r,a.1 = 1 ∧ b.1 = v := by
  obtain ⟨r,used,sign,loc⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp used with old | extra
  · obtain ⟨c,hc,a,ha,b,hb,eqA,eqB⟩ := fano_touches_one v
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,sign,loc⟩))
    exact ⟨c,List.mem_append_left _ hc,a,ha,b,hb,eqA,eqB⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp extra
    exact ⟨_,used,(1,true),by simp [extraRow],(v,sign),loc,rfl,rfl⟩

theorem enlarged_unsat (n : Nat) : ¬ (enlarged n).Satisfiable := by
  rintro ⟨a,model⟩
  have parts := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
  exact FanoConditional.fano_unsat ⟨a,parts.1⟩

theorem enlarged_feedback_none (n : Nat) : Feedback.solve (enlarged n) = none :=
  signed_linear_feedback_declines (enlarged_simple n) (enlarged_linear n) (enlarged_exterior n)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier.Controls
