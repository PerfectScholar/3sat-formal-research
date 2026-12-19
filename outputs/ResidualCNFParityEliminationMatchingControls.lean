import ResidualCNFParityEliminationMatchingNative

/-! Four triangles for three colours, and the same support with one private colour. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport

abbrev TSlot := ConditionalHull.Pair.Stability.TrianglePacking.Slot
open ConditionalHull.Pair.Stability.TrianglePacking (ends name slots relations)

set_option maxHeartbeats 5600000
set_option maxRecDepth 13200

def privateSlot : TSlot := (3,0)

def removeConflict (p : TSlot × TSlot) : Bool :=
  (p.1.1 != p.2.1) && (p.1 == privateSlot || p.2 == privateSlot)

def privateOption : ParityCNF :=
  (relations.filter fun p => !removeConflict p).map
    fun (x,y) => [([(ends x).1,(ends x).2],true), ([(ends y).1,(ends y).2],true)]

def input (extra : Bool) : ParityCNF :=
  if extra then privateOption else ConditionalHull.Pair.Stability.TrianglePacking.input

def colour (extra : Bool) (s : TSlot) : Nat :=
  if extra && s == privateSlot then 3 else s.2.val

def paint (extra : Bool) (a : ChoiceMatching.Choice) : ChoiceMatching.Choice :=
  (0,((slots.find? fun s => name s == a.2.1).map (colour extra)).getD 0,false)

def expectedRows : CNF Nat :=
  List.ofFn fun i : Fin 4 => [(name (i,0),false),(name (i,1),false),(name (i,2),false)]

theorem same_support : (supportEdges (input true)).toFinset = (supportEdges (input false)).toFinset := by
  decide +kernel

theorem shape_passes (extra : Bool) : shapeCheck (input extra) = true := by
  cases extra <;> decide +kernel

theorem ready_passes (extra : Bool) : ready (Fundamental.prepare (input extra)) = true := by
  cases extra <;> decide +kernel

theorem choice_rows (extra : Bool) : choices (Fundamental.prepare (input extra)) = expectedRows := by
  cases extra <;> decide +kernel

private def precheck (extra : Bool) : Bool :=
  let pool := ChoicePair.options expectedRows.zipIdx
  let frame := labelFrame (input extra)
  pool.all fun a => pool.all fun b =>
    (a.1 == b.1) || (ChoicePath.compatible frame a.2 b.2 == decide (paint extra a ≠ paint extra b))

private theorem precheck_passes (extra : Bool) : precheck extra = true := by
  cases extra <;> decide +kernel

theorem verified_scheme (extra : Bool) :
    ChoiceMatching.Scheme (labelFrame (input extra)) (ChoicePair.options expectedRows.zipIdx) (paint extra) := by
  intro a ha b hb apart
  have passed := precheck_passes extra
  change (ChoicePair.options expectedRows.zipIdx).all (fun x =>
    (ChoicePair.options expectedRows.zipIdx).all (fun y => (x.1 == y.1) ||
      (ChoicePath.compatible (labelFrame (input extra)) x.2 y.2 == decide (paint extra x ≠ paint extra y)))) = true at passed
  have havePair := List.all_eq_true.mp (List.all_eq_true.mp passed a ha) b hb
  exact beq_iff_eq.mp ((Bool.or_eq_true_iff.mp havePair).resolve_left (fun h => apart (beq_iff_eq.mp h)))

theorem entry_answers (extra : Bool) : ∃ b, specialize (input extra) = some b := by
  let f := input extra
  let ds := expectedRows.zipIdx
  let pool := ChoicePair.options ds
  let marked := ChoiceMatching.tags (labelFrame f) pool
  have checked : ChoiceMatching.verified (labelFrame f) marked = true :=
    ChoiceMatching.discovers_scheme (verified_scheme extra)
  refine ⟨ChoiceMatching.decideMatch (ChoiceMatching.lists marked ds),?_⟩
  rw [specialize,ite_eq_left (shape_passes extra),solve,ite_eq_left (ready_passes extra),choice_rows]
  change ChoiceMatching.attempt (labelFrame f) expectedRows = _
  unfold ChoiceMatching.attempt ChoiceMatching.checked
  change (if ChoiceMatching.verified (labelFrame f) marked then some (ChoiceMatching.lists marked ds) else none).map
    ChoiceMatching.decideMatch = _
  rw [ite_eq_left checked]
  rfl

theorem previous_unanswered : ConditionalHull.Pair.specialize 0 (input false) = none :=
  ConditionalHull.Pair.Stability.TrianglePacking.pair_entry_open

theorem original_refuted : specialize (input false) = some false := by
  obtain ⟨b,hit⟩ := entry_answers false
  cases b
  · exact hit
  · exact (ConditionalHull.Pair.Stability.TrianglePacking.input_unsatisfiable ((specialize_exact hit).mp rfl)).elim

def positiveWitness (v : Nat) : Bool := [2,4,6,11].contains v

theorem positive_witness : parityEval (input true) positiveWitness = true := by decide +kernel

theorem private_option_accepted : specialize (input true) = some true := by
  obtain ⟨b,hit⟩ := entry_answers true
  have yes := (specialize_exact hit).mpr ⟨positiveWitness,positive_witness⟩
  simpa [yes] using hit

def pathConflicts : CanonicalResidual.AffineAbsorption.State :=
  ([⟨[0],false⟩,⟨[1],false⟩,⟨[2],false⟩],
    [[(0,true),(1,true)],[(1,true),(2,true)]])

theorem path_conflicts_declined : ready pathConflicts = true ∧ solve pathConflicts = none := by
  decide +kernel

def unitRestricted : CanonicalResidual.AffineAbsorption.State :=
  ([⟨[0,1,2],false⟩], [[(0,true)],[(1,true),(1,true)]])

theorem unit_candidates_removed : choices unitRestricted = [[(2,false)]] ∧ solve unitRestricted = some true := by
  decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Controls
