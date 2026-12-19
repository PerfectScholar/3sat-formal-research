import ResidualSemanticSupportPrivateWitnessFusionTaggedEntry
import ResidualSemanticSupportPrivateWitnessFusionBatchControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Controls

open Join (Board Factor)
open Permutation.Controls (overlapping overlappingLeft overlappingRight)
open Batch.Controls (scopeOnlyBarrier sameScopeDifferentRows mixed proposed)

set_option maxHeartbeats 2200000
set_option maxRecDepth 19500

def realCollision : State := initial overlapping

def oldLeft : Job := ((overlappingLeft.1,0),(overlappingLeft.2,2))
def oldRight : Job := ((overlappingRight.1,1),(overlappingRight.2,3))

theorem real_collision_retains_other_summary :
    (summary realCollision oldLeft).1 = oldRight.1.1 ∧
    (summary realCollision oldLeft).2 ≠ oldRight.1.2 ∧
    accepts realCollision [oldLeft,oldRight] = true ∧
    (run realCollision [oldLeft,oldRight]).length = 2 ∧
    (run realCollision [oldRight,oldLeft]).length = 2 := by
  decide +kernel

theorem real_collision_commutes :
    (run realCollision [oldLeft,oldRight]).Perm (run realCollision [oldRight,oldLeft]) :=
  run_perm (accepts_exact.mp (show accepts realCollision [oldLeft,oldRight] = true from by decide +kernel))
    (List.Perm.swap _ _ _)

theorem prior_false_negative_admitted :
    accepts (initial scopeOnlyBarrier) [oldLeft,((sameScopeDifferentRows.1,1),(sameScopeDifferentRows.2,3))] = true := by
  decide +kernel

def duplicate : State := initial [overlappingLeft.1,overlappingLeft.1,overlappingRight.1]
def takeOne : Job := ((overlappingLeft.1,0),(overlappingRight.1,2))

theorem identical_occurrences_are_separate :
    accepts duplicate [takeOne] = true ∧
      (overlappingLeft.1,1) ∈ replace duplicate takeOne ∧
      (overlappingLeft.1,0) ∉ rest duplicate takeOne ∧
      (replace duplicate takeOne).length = 2 := by
  decide +kernel

theorem repeated_key_rejected : accepts duplicate [takeOne,takeOne] = false := by
  decide +kernel

private def mix (ts : State) : List Nat × Option Nat :=
  (jobKeys (greedy ts),(attempt ts (greedy ts)).map bits)

/-- info: ([2, 3, 0, 1], some 70) -/
#guard_msgs in
#eval mix realCollision

/-- info: ([4, 5, 2, 3, 0, 1], some 5381) -/
#guard_msgs in
#eval mix (initial mixed)

/-- info: (none, some true) -/
#guard_msgs in
#eval (raw NAE.fano, raw (NAE.fano.drop 2))

/-- info: [(4195, ([4, 5, 2, 3, 0, 1], some 7860), 7860), (3736, ([4, 5, 2, 3, 0, 1], some 5577), 11)] -/
#guard_msgs in
#eval [Peak.Controls.full,Peak.Controls.missing].map (fun ts =>
  let root := initial ts
  (bits root,mix root,bits (runWithin (2 * bits root) root)))

/-- info: (8390, 4, ([4, 6, 0, 2], some 9366), true) -/
#guard_msgs in
#eval
  let root := initial Peak.Controls.full
  let cap := 2 * bits root
  let halted := advance cap root
  (cap, halted.length, mix halted, advance cap halted == halted)

/-- info: (some false, some true) -/
#guard_msgs in
#eval (solve 0 0 NAE.fano, solve 0 0 (NAE.fano.drop 2))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Controls
