import ResidualMonotoneSelectorSharedPlan

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
  (combine combine_exact combine_known)

set_option maxRecDepth 8500
set_option maxHeartbeats 2800000

abbrev Closed := AffineDenialFusion.Query

def closeCore (f : CNF Nat) : Closed := Feedback.closedRows ([],f)

def rootReply (closed : Closed) : Option Bool :=
  if XORSAT.solve closed.1 then SeedBinary.solve closed else some false

def attach (closed : Closed) (extra : CNF Nat) : Closed := (closed.1,closed.2 ++ extra)

def answerDelta (closed : Closed) (root : Option Bool) (extra : CNF Nat) : Option Bool :=
  if extra.isEmpty then root else Feedback.decide (attach closed extra)

def solveClosed (p : Plan) (closed : Closed) : Option Bool :=
  let root := rootReply closed
  if root == some false then some false
  else combine ((differences p).map (answerDelta closed root))

def solvePlan (p : Plan) : Option Bool :=
  if p.2.2.isEmpty then some false else solveClosed p (closeCore p.1)

def run (q : Query) : Option Bool := if valid q.1 then solvePlan (makePlan q) else none

theorem attach_exact (core extra : CNF Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (attach (closeCore core) extra) a ↔
      (core ++ extra : CNF Nat).eval a = true := by
  have root : (closeCore core).1.Holds a ∧ (closeCore core).2.eval a = true ↔
      core.eval a = true := by
    simpa only [closeCore,AffineUnitPropagation.Holds,AffineSystem.Holds,List.not_mem_nil,
      false_implies,implies_true,true_and] using Feedback.closedRows_exact ([],core) a
  simpa only [attach,AffineUnitPropagation.Holds,CNF.eval_append,Bool.and_eq_true,and_assoc] using
    (and_congr_left fun (_ : extra.eval a = true) => root)

theorem root_exact {core : CNF Nat} {b : Bool} (hit : rootReply (closeCore core) = some b) :
    b = true ↔ core.Satisfiable := decideSource_exact hit

theorem answerDelta_exact {core extra : CNF Nat} {b : Bool}
    (hit : answerDelta (closeCore core) (rootReply (closeCore core)) extra = some b) :
    b = true ↔ (core ++ extra : CNF Nat).Satisfiable := by
  unfold answerDelta at hit
  cases extra with
  | nil =>
    have root : rootReply (closeCore core) = some b := by simpa only [List.isEmpty_nil,ite_true] using hit
    simpa only [List.append_nil] using root_exact root
  | cons r rows =>
    have reply : Feedback.decide (attach (closeCore core) (r :: rows)) = some b := by
      simpa only [List.isEmpty_cons,Bool.false_eq_true,ite_false] using hit
    exact (Feedback.decide_exact reply).trans (exists_congr (attach_exact core (r :: rows)))

private theorem solveClosed_exact {p : Plan} {b : Bool} (hit : solveClosed p (closeCore p.1) = some b) :
    b = true ↔ ∃ k ∈ p.2.2,(merged p k).Satisfiable := by
  let closed := closeCore p.1
  let info := rootReply closed
  let check := answerDelta closed info
  change (if info == some false then some false else combine ((differences p).map check)) = some b at hit
  split at hit
  · rename_i h
    have dead : ¬ p.1.Satisfiable := fun coreModel =>
      Bool.false_ne_true ((root_exact (beq_iff_eq.mp h)).mpr coreModel)
    rw [← Option.some.inj hit]
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨k,_,a,good⟩
    have fit : p.1.eval a = true ∧ (select p.2.1 k).eval a = true := by
      simpa only [merged,CNF.eval_append,Bool.and_eq_true] using good
    exact dead ⟨a,fit.1⟩
  · constructor
    · intro yes
      obtain ⟨extra,used,reply⟩ := List.mem_map.mp ((combine_exact hit).mp yes)
      obtain ⟨k,chosen,rfl⟩ := (differences_exact ..).mp used
      exact ⟨k,chosen,(answerDelta_exact reply).mp rfl⟩
    · rintro ⟨k,used,good⟩
      have posted := (differences_exact p (select p.2.1 k)).mpr ⟨k,used,rfl⟩
      cases reply : check (select p.2.1 k) with
      | none => exact combine_known hit (List.mem_map.mpr ⟨_,posted,reply⟩)
      | some b' =>
        have yes := (answerDelta_exact reply).mpr good
        exact (combine_exact hit).mpr (List.mem_map.mpr ⟨_,posted,yes ▸ reply⟩)

theorem solvePlan_exact {p : Plan} {b : Bool} (hit : solvePlan p = some b) :
    b = true ↔ ∃ k ∈ p.2.2,(merged p k).Satisfiable := by
  unfold solvePlan at hit
  split at hit
  · rename_i noBranches
    rw [← Option.some.inj hit]
    have empty : p.2.2 = [] := List.isEmpty_iff.mp noBranches
    simp only [empty,List.not_mem_nil,false_and,exists_false,Bool.false_eq_true,iff_self]
  · exact solveClosed_exact hit

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ ∃ a : Assignment,inputModels q a := by
  unfold run at hit
  split at hit
  · rename_i checked
    exact (solvePlan_exact hit).trans ((jobs_exact checked).trans (plan_exact q)).symm
  · contradiction

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared
