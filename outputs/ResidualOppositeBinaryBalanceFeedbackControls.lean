import ResidualOppositeBinaryBalanceFeedbackNative
import ResidualOppositeBinaryBalanceControls
import ResidualColourPaletteBoundaryGateWitnessFeedbackBarrierControls

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open CanonicalResidual.NAE (fano)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
attribute [local irreducible] snapshot

def fanoQuery : Query := ([],fano)

theorem fano_offer_twelve : offer (fanoQuery,((1,2),false)) = true := by
  apply offer_of_excluded
  exact Bool.and_eq_true_iff.mpr ⟨OppositeBinaryBalance.Controls.fano_opposite_phase_refuted,
    OppositeBinaryBalance.Controls.fano_other_opposite_phase_refuted⟩

theorem fano_13_forward : phaseImpossible fanoQuery (1,3) false true = true := by
  decide +kernel

theorem fano_13_backward : phaseImpossible fanoQuery (1,3) true false = true := by
  decide +kernel

theorem fano_offer_thirteen : offer (fanoQuery,((1,3),false)) = true := by
  exact offer_of_excluded (Bool.and_eq_true_iff.mpr ⟨fano_13_forward,fano_13_backward⟩)

theorem fano_keeps_twelve : parityRow ((1,2),false) ∈ (snapshot fanoQuery).1 := by
  apply snapshot_contains_initial (q := fanoQuery) (t := ((1,2),false)) _ fano_offer_twelve
  exact catalogue_exact.mpr (by decide +kernel)

theorem fano_keeps_thirteen : parityRow ((1,3),false) ∈ (snapshot fanoQuery).1 := by
  apply snapshot_contains_initial (q := fanoQuery) (t := ((1,3),false)) _ fano_offer_thirteen
  exact catalogue_exact.mpr (by decide +kernel)

theorem fano_quotient_refuted : Feedback.decide fanoQuery = some false :=
  decide_of_collapsed_nae (q := fanoQuery) (u := 1) (v := 2) (w := 3)
    fano_keeps_twelve fano_keeps_thirteen (by decide +kernel) (by decide +kernel)

theorem fano_entry_gap :
    CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.solve fano = none ∧ Feedback.decide fanoQuery = some false :=
  ⟨CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier.Controls.fano_feedback_none,fano_quotient_refuted⟩

private theorem raw_of_negative {f : CNF Nat} (new : Feedback.decide ([],f) = some false) :
    Feedback.run f = some false := by
  cases old : CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run f with
  | none =>
    simp [Feedback.run,old,new]
  | some b =>
    cases b
    · exact preserves_previous_answer old
    · obtain ⟨a,h⟩ := (CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run_exact old).mp rfl
      have candidate : AffineUnitPropagation.Holds (([] : Equations),f) a :=
        ⟨by simp [AffineSystem.Holds],h⟩
      have impossible := (decide_exact new).mpr ⟨a,candidate⟩
      cases impossible

theorem fano_raw_refuted : Feedback.run fano = some false :=
  raw_of_negative fano_quotient_refuted

def repaired : CNF Nat := OppositeBinaryBalance.Controls.repaired

def repairWitness : Assignment := fun v => (v == 2) || (v == 5) || (v == 6)

theorem repaired_witness : AffineUnitPropagation.Holds (([] : Equations),repaired) repairWitness := by
  constructor
  · simp [AffineSystem.Holds]
  · decide +kernel

theorem repaired_does_not_learn_false_equality :
    parityRow ((1,2),false) ∉ (snapshot (([] : Equations),repaired)).1 := by
  intro marked
  have has := (snapshot_exact (([] : Equations),repaired) repairWitness).mpr repaired_witness
  have wrong := agrees_of_parity (has.1 _ marked)
  change false = true at wrong
  cases wrong

theorem repaired_offer_declines : offer ((([] : Equations),repaired),((1,2),false)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have same := agrees_of_parity (offer_sound accepted repaired_witness)
  change false = true at same
  cases same

def alreadyLinked : Equations := [parityRow ((0,1),false),parityRow ((1,2),true)]

theorem transitive_link_known : known (alreadyLinked,((0,2),true)) = true := by
  decide +kernel

theorem transitive_wrong_sign_new : known (alreadyLinked,((0,2),false)) = false := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Feedback.Controls
