import ResidualAffineHallPairFeedback
import ResidualContextGroundPairSaturationBarrier

namespace CanonicalResidual.AffineHallDemands.PairFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial

set_option maxHeartbeats 9000000
set_option maxRecDepth 4096

def phase (x : Nat) : Bool := x%3 != 0

def conflicts (x y : Nat) : Bool :=
  x < y && ((x/3 == y/3) || ((y/3 == x/3+1) && (phase x != phase y)) ||
    ((y/3 == x/3+3) && (phase x == phase y)))

def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def cycleFrame : CNF Nat := (List.range 12).flatMap fun x =>
  ((List.range 12).filter (conflicts x)).map (edge x)

def cycleRows : CNF Nat := FixedPoint.Barrier.holes.map fun (xs : List Nat) => xs.map fun x => (x,true)
def cycleStage : Stage := stage cycleFrame cycleRows

def cycleMixed : Mixed := (FixedPoint.Barrier.board,cycleFrame)
def cycleRaw : CNF Nat := AffineScopedImage.reify FixedPoint.Barrier.gates cycleFrame

theorem raw_decodes : Raw.decode cycleRaw = cycleMixed := by
  apply beq_iff_eq.mp
  decide +kernel

theorem raw_width : ∀ c ∈ cycleRaw,c.length ≤ 3 := by
  have checked : cycleRaw.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp checked c hc)

theorem cycle_input_stage : stage (prepare cycleMixed).2.2 (demands (projected (prepare cycleMixed) [])) = cycleStage := by
  have table : (prepare cycleMixed).2.2 = cycleFrame := by apply beq_iff_eq.mp; decide +kernel
  have rows : demands (projected (prepare cycleMixed) []) = cycleRows := by apply beq_iff_eq.mp; decide +kernel
  rw [table,rows,cycleStage]

theorem before_feedback_matches : refutesMenus cycleFrame cycleRows = false := by decide +kernel

theorem each_single_probe_matches : (List.range 12).all (fun x =>
    !rejects (extend cycleStage.1 []) [(x,false)]) = true := by decide +kernel

def oppositePairs (x : Nat) : CNF Nat := [6,7,8].map (edge x)

private theorem oppositePairs_learned {x : Nat} (used : x ∈ ([0,1,2] : List Nat)) :
    oppositePairs x ⊆ run cycleStage 1 := by
  have both : ([0,1,2] : List Nat).all (fun y => (oppositePairs y).all (fun r =>
      cycleStage.2.contains r && rejects (extend cycleStage.1 []) r)) = true := by decide +kernel
  intro r hr
  have check := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp both x used) r hr)
  exact round_learns cycleStage 0 (List.contains_iff_mem.mp check.1) check.2

private theorem firstUnits_learned : [[(0,false)],[(1,false)],[(2,false)]] ⊆ run cycleStage 2 := by
  have each : ([0,1,2] : List Nat).all (fun x => cycleStage.2.contains [(x,false)] &&
      rejects (extend cycleStage.1 (oppositePairs x)) [(x,false)]) = true := by decide +kernel
  intro r hr
  have options : r ∈ ([0,1,2] : List Nat).map (fun x => [(x,false)]) := hr
  obtain ⟨x,used,rfl⟩ := List.mem_map.mp options
  have check := Bool.and_eq_true_iff.mp (List.all_eq_true.mp each x used)
  exact round_learns cycleStage 1 (List.contains_iff_mem.mp check.1)
    (rejects_mono cycleStage.1 (oppositePairs_learned used) _ check.2)

theorem two_rounds_refute : rejects (extend cycleStage.1 (run cycleStage 2)) [] = true := by
  apply rejects_mono cycleStage.1 firstUnits_learned
  decide +kernel

theorem cycle_refuted : refutesWith (prepare cycleMixed) [] = true := by
  unfold refutesWith
  rw [cycle_input_stage]
  exact refutes_of_round cycleStage (by decide +kernel) two_rounds_refute

theorem raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width cycleRaw = some false := by
  simp only [solveCNF,raw_decodes,attempt,cycle_refuted,ite_true,Option.orElse_some]

def repaired : Mixed := (FixedPoint.Barrier.board,cycleFrame.filter (· != edge 0 9))
def repairModel (x : Nat) : Bool := ([0,3,6,9] : List Nat).contains x

theorem repaired_model : Satisfiable repaired :=
  ⟨repairModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem repaired_not_refuted : refutesWith (prepare repaired) [] = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,board,ordinary⟩ := repaired_model
  have onFrame := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.binary_frame_keeps
    (s := repaired) (a := a) ⟨board,ordinary⟩
  exact Bool.false_ne_true (refutes_with_sound repaired (r := []) hit board onFrame)

end CanonicalResidual.AffineHallDemands.PairFeedback.Controls
