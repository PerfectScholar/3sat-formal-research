import ResidualAffineHallDemands
import ResidualContextGroundPairSaturationBarrier

namespace CanonicalResidual.AffineHallDemands.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin SemanticSupport ProjectionWidth BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation (binaryFrame)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial

set_option maxHeartbeats 6000000
set_option maxRecDepth 3072

theorem stalled_case_refuted : refutes (prepare FixedPoint.Barrier.source) [] = true := by decide +kernel

theorem stalled_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width FixedPoint.Barrier.input = some false := by
  simp only [solveCNF,FixedPoint.Barrier.raw_decode,attempt,stalled_case_refuted,ite_true,
    Option.orElse_some]

def relaxedTable : CNF Nat := FixedPoint.Barrier.frame ++
  [[(12,false),(15,false)],[(12,false),(16,false)],[(13,false),(15,false)]]

def relaxedRows : CNF Nat :=
  (FixedPoint.Barrier.holes ++ [[12,13,14],[15,16,17]]).map fun (row : List Nat) => row.map fun v => (v,true)

theorem exact_class_gate_misses : ChoiceMatching.attempt relaxedTable relaxedRows = none := by
  apply beq_iff_eq.mp
  decide +kernel

theorem enough_labels_overall : (menus relaxedTable relaxedRows).length ≤
    (ChoiceMatching.palette (menus relaxedTable relaxedRows)).length := by decide +kernel

theorem hall_subset_refutes : refutesMenus relaxedTable relaxedRows = true := by decide +kernel

def conditionedGates : List AffineCertificate.Gate :=
  [(0,1,2,true),(3,4,5,true),(6,7,8,true),(9,10,13,false),(11,12,13,false)]

def target : Clause Nat := [(12,false),(14,true),(15,true)]
def flippedTarget : Clause Nat := [(12,true),(14,true),(15,true)]

def conditioned : Mixed := (conditionedGates.map AffineCertificate.equation,target :: FixedPoint.Barrier.frame)

def satisfying (v : Nat) : Bool := ([0,4,8] : List Nat).contains v

theorem conditioned_model : conditioned.1.Holds satisfying ∧ conditioned.2.eval satisfying = true :=
  ⟨(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem removes_conditioned_target : drop (prepare conditioned) target = true := by decide +kernel

theorem keeps_flipped_target : drop (prepare conditioned) flippedTarget = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have model := conditioned_model
  have onFrame : (binaryFrame conditioned).eval satisfying = true := by decide +kernel
  have yes := refutes_sound conditioned (Bool.and_eq_true_iff.mp bad).2 model.1 onFrame
  have no : flippedTarget.eval satisfying = false := by decide +kernel
  exact Bool.false_ne_true (no.symm.trans yes)

def signedFrame : CNF Nat := [[(0,false),(2,true)],[(2,false),(1,false)]]

theorem signed_implication_excludes_pair : ChoicePath.compatible signedFrame (0,true) (1,true) = true ∧
    ChoicePath.compatible (consequenceTable signedFrame) (0,true) (1,true) = false := by
  constructor <;> decide +kernel

def chainTable : CNF Nat := [[(0,false),(1,false)],[(1,false),(2,false)],[(2,false),(3,false)]]
def forcedRows : CNF Nat := [[(0,true)],[(1,true)],[(2,true)],[(3,true)]]

theorem complete_matching_can_miss_conflict : refutesMenus chainTable forcedRows = false ∧
    ¬ ∃ a,chainTable.eval a = true ∧ forcedRows.eval a = true := by
  constructor
  · decide +kernel
  · rintro ⟨a,base,rows⟩
    have pos0 := (CNF.eval_eq_true_iff ..).mp rows [(0,true)] (by decide +kernel)
    have pos1 := (CNF.eval_eq_true_iff ..).mp rows [(1,true)] (by decide +kernel)
    have no := (CNF.eval_eq_true_iff ..).mp base [(0,false),(1,false)] (by decide +kernel)
    simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,beq_true,Bool.or_false] at pos0 pos1
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,pos0,pos1] at no

end CanonicalResidual.AffineHallDemands.Controls
