import ResidualContextGroundConditionedBinary
import ResidualContextGroundSharedPruningControls
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (literal_false)

set_option maxHeartbeats 1650000
set_option maxRecDepth 15500

theorem binary_summary_size (s : Mixed) (r : Clause Nat) :
    let n := (Relaxation.binaryFrame s).distinctVars.length
    (summary (setup s).1 (SharedAffineDenialReplay.condition (setup s).1 r) (setup s).2.2).length ≤
      1 + 2 * n + 4 * n ^ 2 := by
  change (_ : Nat) ≤ 1 + 2 * (Relaxation.binaryFrame s).distinctVars.length +
    4 * (Relaxation.binaryFrame s).distinctVars.length ^ 2
  rw [← BinaryCoreSummary.catalog_length (Relaxation.binaryFrame s).distinctVars]
  exact List.length_filter_le _ _

def gate : AffineCertificate.Gate := (0,1,2,false)
def exclusion : Clause Nat := [(1,false),(2,false)]
def goalRow (sign : Bool) : Clause Nat := [(1,false),(0,sign),(3,true)]
def source (sign : Bool) : Mixed := ([AffineCertificate.equation gate],[exclusion,goalRow sign])
def formula (sign : Bool) : CNF Nat := AffineScopedImage.reify [gate] [exclusion,goalRow sign]

theorem raw_width (sign : Bool) : ∀ r ∈ formula sign,r.length ≤ 3 := by
  have all : (formula sign).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by cases sign <;> decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp all r used)

theorem raw_decode (sign : Bool) : Raw.decode (formula sign) = source sign := by
  cases sign <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem pins_of_denial {a : Nat → Bool} (denial : (goalRow true).eval a = false) :
    a 1 = true ∧ a 0 = false := by
  change (Literal.eval a (1,false) || (Literal.eval a (0,true) || (Literal.eval a (3,true) || false))) = false at denial
  simp only [Bool.or_eq_false_iff,Bool.or_false,literal_false,Bool.not_false,Bool.not_true] at denial
  exact ⟨denial.1,denial.2.1⟩

private theorem signal_units (s : Mixed) (present : goalRow true ∈ s.2)
    (edge : exclusion ∈ Relaxation.binaryFrame s) (gateIn : AffineCertificate.equation gate ∈ s.1) :
    ∀ v ∈ [1,2], [(v,true)] ∈ summary (setup s).1
      (SharedAffineDenialReplay.condition (setup s).1 (goalRow true)) (setup s).2.2 := by
  intro v node
  have occurs : v ∈ (Relaxation.binaryFrame s).distinctVars := by
    apply CNF.mem_distinctVars.mpr
    rcases List.mem_pair.mp node with rfl | rfl
    · exact CNF.mem_vars.mpr ⟨exclusion,edge,false,by simp [exclusion]⟩
    · exact CNF.mem_vars.mpr ⟨exclusion,edge,false,by simp [exclusion]⟩
  apply (summary_exact s present _).mpr
  refine ⟨(BinaryCoreSummary.catalog_spec _ _).mpr ⟨by simp,?_⟩,?_⟩
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact occurs
  · intro a model denial
    obtain ⟨x,h⟩ := pins_of_denial denial
    have inCore : AffineCertificate.equation gate ∈ core s :=
      List.mem_append_left _ (List.mem_append_left _ gateIn)
    have equation := model _ inCore
    change a 0 + (a 1 + (a 2 + 0)) = false at equation
    have y : a 2 = true := by
      rw [h,x,add_zero] at equation
      have yes : true + a 2 = false := by
        simpa only [show (false : Bool) = 0 from rfl,zero_add] using equation
      revert yes
      cases a 2 <;> decide
    rcases List.mem_pair.mp node with rfl | rfl
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(1,true),by simp,x⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,true),by simp,y⟩

theorem joint_signal_refutes (s : Mixed) (present : goalRow true ∈ s.2)
    (edge : exclusion ∈ Relaxation.binaryFrame s) (gateIn : AffineCertificate.equation gate ∈ s.1) :
    refuted (setup s) (goalRow true) = true := by
  unfold refuted
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
  have all := (CNF.eval_eq_true_iff ..).mp model
  have x := all [(1,true)] (List.mem_append_right _ (signal_units s present edge gateIn 1 (by simp)))
  have y := all [(2,true)] (List.mem_append_right _ (signal_units s present edge gateIn 2 (by simp)))
  have edge := all exclusion (List.mem_append_left _ edge)
  simp [Clause.eval_cons,Literal.eval] at x y
  simp [exclusion,Clause.eval_cons,Literal.eval,x,y] at edge

theorem previous_pruning_retains : (Prune.prune (source true)).2 = (source true).2 :=
  Prune.Control.two_relaxations_miss_joint_consequence.1

theorem target_deleted : (prune (source true)).2 = [exclusion] := by
  have hit := joint_signal_refutes (source true) (by simp [source]) (by decide +kernel) (by simp [source])
  change [exclusion,goalRow true].filter (fun r => !drop (setup (source true)) r) = [exclusion]
  simp only [List.filter_cons,List.filter_nil,drop,show Prune.ternary exclusion = false from rfl,
    show Prune.ternary (goalRow true) = true from rfl,Bool.false_and,Bool.true_and,hit,
    Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]

theorem flipped_target_has_model :
    ∃ a : Nat → Bool, (source false).1.Holds a ∧
      (Relaxation.binaryFrame (source false)).eval a = true ∧ (goalRow false).eval a = false := by
  let a (v : Nat) := v == 0 || v == 1
  exact ⟨a,by
    intro e used
    obtain rfl := List.mem_singleton.mp used
    decide +kernel,by decide +kernel,by decide +kernel⟩

theorem flipped_target_not_deleted : goalRow false ∈ (prune (source false)).2 := by
  have used : goalRow false ∈ (source false).2 := by simp [source]
  refine List.mem_filter.mpr ⟨used,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro dropped
  obtain ⟨a,p,f,bad⟩ := flipped_target_has_model
  have good := refuted_sound (source false) used (Bool.and_eq_true_iff.mp dropped).2 p f
  exact Bool.false_ne_true (bad.symm.trans good)

theorem raw_solved_after_deletion (rank cap held width : Nat) :
    solveCNF rank cap held width (formula true) = some true := by
  have solved : attempt rank cap held width (Raw.decode (formula true)) = some true := by
    rw [raw_decode,attempt,finish]
    have same : prune (source true) = ([AffineCertificate.equation gate],[exclusion]) :=
      Prod.ext rfl target_deleted
    rw [same]
    have decided : AffineBinaryAbsorption.solveBinary ([AffineCertificate.equation gate],[exclusion]) = some true := by
      decide +kernel
    rw [decided,Option.orElse_some]
  rw [solveCNF,solved,Option.orElse_some]

def island : AffineCertificate.Gate := (4,5,6,false)

def taggedSource : Mixed :=
  ([AffineCertificate.equation gate,AffineCertificate.equation island],
    [exclusion,[(4,false),(4,true)],[(5,false),(5,true)],[(6,false),(6,true)],goalRow true])

theorem old_global_width_check_declines :
    AffineBinaryAbsorption.proves (AffineBinaryAbsorption.frame taggedSource) (goalRow true) = false := by
  decide +kernel

theorem conditioned_binary_summary_still_refutes :
    refuted (setup taggedSource) (goalRow true) = true :=
  joint_signal_refutes taggedSource (by simp [taggedSource]) (by decide +kernel) (by simp [taggedSource])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Controls
