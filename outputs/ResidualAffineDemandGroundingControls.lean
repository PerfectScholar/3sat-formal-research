import ResidualAffineDemandGrounding
import ResidualAffineHallPairFeedbackBarrier

namespace CanonicalResidual.AffineHallDemands.DemandGrounding.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth
open AffineClauseVolume (Satisfiable)
open PairFeedback.Barrier (wheelMixed wheelRaw wheelFrame wheelGates wheelRow edge)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

set_option maxHeartbeats 7000000
set_option maxRecDepth 3072

theorem wheel_seed_only_wide : ∀ l ∈ wheelRow 0, thin (ContextGround.rewrite wheelMixed [l]) = false := by
  have check : (wheelRow 0).all (fun l => !thin (ContextGround.rewrite wheelMixed [l])) = true := by decide +kernel
  intro l used
  have tested := List.all_eq_true.mp check l used
  simpa only [Bool.not_eq_true'] using tested

theorem wheel_grounded_narrow : ∀ l ∈ wheelRow 0, thin (grounded (prepare wheelMixed) l) = true := by
  have check : (wheelRow 0).all (fun l => thin (grounded (prepare wheelMixed) l)) = true := by decide +kernel
  exact List.all_eq_true.mp check

theorem wheel_all_center_colours_rejected : ∀ l ∈ wheelRow 0, phase (prepare wheelMixed) l = some false := by
  intro l used
  obtain ⟨b,exactPhase⟩ : ∃ b,phase (prepare wheelMixed) l = some b :=
    ⟨_,phase_of_thin (prepare wheelMixed) l (wheel_grounded_narrow l used)⟩
  cases b
  · exact exactPhase
  · obtain ⟨a,board,ordinary,_⟩ := (phase_exact exactPhase).mp rfl
    exact (PairFeedback.Barrier.wheel_mixed_unsatisfiable ⟨a,board,ordinary⟩).elim

theorem wheel_raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width wheelRaw = some false := by
  have row : wheelRow 0 ∈ demandRows wheelMixed := by decide +kernel
  have found := attempt_of_scan (scan_rejects_demand row wheel_all_center_colours_rejected)
  simp [solveCNF,PairFeedback.Barrier.wheel_raw_decodes,found]

def repairedFrame : CNF Nat := wheelFrame.filter (· != edge 4 16)
def repaired : Mixed := (wheelMixed.1,repairedFrame)
def repairedRaw : CNF Nat := AffineScopedImage.reify wheelGates repairedFrame
def repairModel (x : Nat) : Bool := ([0,4,8,10,14,16] : List Nat).contains x

theorem repaired_model : repaired.1.Holds repairModel ∧ repaired.2.eval repairModel = true :=
  ⟨(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem repaired_center_accepted : phase (prepare repaired) (0,true) = some true := by
  have small : thin (grounded (prepare repaired) (0,true)) = true := by decide +kernel
  obtain ⟨b,exactPhase⟩ : ∃ b,phase (prepare repaired) (0,true) = some b :=
    ⟨_,phase_of_thin (prepare repaired) (0,true) small⟩
  cases b
  · have consistent := (phase_exact exactPhase).mpr ⟨repairModel,repaired_model.1,repaired_model.2,rfl⟩
    exact False.elim (Bool.false_ne_true consistent)
  · exact exactPhase

theorem repaired_raw_accepted (rank cap held width : Nat) : solveCNF rank cap held width repairedRaw = some true := by
  have decode : Raw.decode repairedRaw = repaired := by apply beq_iff_eq.mp; decide +kernel
  have item : (0,true) ∈ (demandRows repaired).flatten := by decide +kernel
  have found := attempt_of_scan (scan_accepts_phase item repaired_center_accepted)
  simp [solveCNF,decode,found]

def signedBoard : Mixed := ([],[[(0,false),(6,true)],[(6,false),(1,false)]])

theorem signed_chain_contributes_grounding :
    BinaryAffine.blocked signedBoard.2 [(0,true),(1,true)] = false ∧
    (1,false) ∈ forced (prepare signedBoard) (0,true) := by
  constructor <;> decide +kernel

end CanonicalResidual.AffineHallDemands.DemandGrounding.Controls
