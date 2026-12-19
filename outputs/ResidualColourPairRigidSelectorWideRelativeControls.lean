import ResidualColourPairRigidSelectorWideRelative
import ResidualColourPairRigidSelectorTripleContextControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.WideRelative.Controls

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (Word)

namespace Wide
export CanonicalResidual.WideRelativeCompletion
  (Request candidate affine binary check compile no_completion_iff compile_domain candidate_implies)
export CanonicalResidual.WideRelativeCompletion.Entry
  (requestOf assemble)
end Wide

def columns : List Nat := [0,1,2,3]

def mixedRows : List Word := [[false,false,false,true],[false,true,true,false],[false,true,true,true],[true,false,true,false],[true,false,true,true],[true,true,false,true]]
def evenMiss : Word := [false,false,false,false]
def oddMiss : Word := [false,false,true,false]

def mixedRequest : Wide.Request := ((columns,mixedRows),[evenMiss,oddMiss])

def hardRows : List Word := [[true,false,false,false],[false,true,false,false],[false,false,true,false],[false,false,false,true],[true,true,true,true]]
def changedRows : List Word := [[true,false,false,false],[false,true,false,false],[false,false,true,false],[false,false,false,true],[false,true,true,true]]

def hardRequest : Wide.Request := ((columns,hardRows),[evenMiss])
def changedRequest : Wide.Request := ((columns,changedRows),[evenMiss])

private theorem hard_zero_affine :
    ScopeAffineSamples.AffineReads (columns,hardRows) (SameScopeTrim.value columns evenMiss) := by
  let points := hardRows.map (SameScopeTrim.value columns)
  have each : ∀ a ∈ points,ScopeAffineSamples.AffineReads (columns,hardRows) a := by
    intro a listed
    obtain ⟨w,used,rfl⟩ := List.mem_map.mp listed
    exact ScopeAffineSamples.row_affine used
  have odd : (points.map (fun _ => true)).sum = true := by decide
  have mixture := ScopeAffineSamples.odd_sum_affine (columns,hardRows) points each odd
  apply (ScopeAffineSamples.affineReads_congr (t := (columns,hardRows))
    (a := fun v => (points.map (fun a => a v)).sum) (b := SameScopeTrim.value columns evenMiss) ?_).mp mixture
  intro v hv
  simp only [columns,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel

theorem hard_declines : Wide.compile hardRequest = none := by
  apply (Wide.no_completion_iff ..).mpr
  refine ⟨evenMiss,List.mem_cons_self,hard_zero_affine,?_⟩
  decide +kernel

theorem flipped_word_compiles : (Wide.compile changedRequest).isSome = true := by
  apply (Wide.compile_domain ..).mpr
  let s : AffineAbsorption.State := ([⟨columns,true⟩],[])
  refine ⟨s,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro e h
      obtain rfl := List.mem_singleton.mp h
      exact fun _ hv => hv
    · exact fun r h => (List.not_mem_nil h).elim
  · intro w h
    change w ∈ changedRows at h
    simp only [changedRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro w h
    obtain rfl := List.mem_singleton.mp h
    decide +kernel



private def frameAccepts (w : Word) : Bool :=
  (Wide.binary mixedRequest.1).eval (SameScopeTrim.value columns w)

private def affineAccepts (w : Word) : Bool :=
  PhaseJoin.AffineRows.test (Wide.affine mixedRequest.1) (SameScopeTrim.value columns w)

/-- info: (false, true, true, false, true) -/
#guard_msgs in
#eval (frameAccepts evenMiss,affineAccepts evenMiss,frameAccepts oddMiss,affineAccepts oddMiss,
  (Wide.compile mixedRequest).isSome)

/-- info: (true, true) -/
#guard_msgs in
#eval ((Wide.compile hardRequest).isNone,(Wide.compile changedRequest).isSome)

private def bits : List Bool := [false,true]

def freeRows : List Word :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d => [a,b,c,d]

def batch : CanonicalResidual.WideRelativeCompletion.Entry.Exterior.Batch :=
  let pin := CanonicalResidual.WideRelativeCompletion.pins columns
  ([],[(columns,freeRows.map pin,mixedRows.map pin)])

/-- info: (16, 6, 10, true) -/
#guard_msgs in
#eval
  let request := Wide.requestOf (columns,freeRows.map (CanonicalResidual.WideRelativeCompletion.pins columns),
    mixedRows.map (CanonicalResidual.WideRelativeCompletion.pins columns))
  (freeRows.length,request.1.2.length,request.2.length,(Wide.assemble batch).isSome)

/-- info: (true, true) -/
#guard_msgs in
#eval ((Wide.compile (([],[]),[[]])).isSome,(Wide.compile (([],[[]]),[[]])).isNone)

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves TripleContext.Controls.cyclic_entry_regression.1,
    attempt_preserves TripleContext.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.WideRelative.Controls

