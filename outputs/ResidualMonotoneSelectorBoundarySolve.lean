import ResidualMonotoneSelectorBoundarySplit

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
  (combine combine_exact combine_known)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

def joinReplies (out inside : Option Bool) : Option Bool :=
  if out == some false || inside == some false then some false
  else if out == some true && inside == some true then some true else none

theorem joinReplies_exact {P Q : Prop} {left right : Option Bool} {b : Bool}
    (lx : ∀ a, left = some a → (a = true ↔ P))
    (rx : ∀ a, right = some a → (a = true ↔ Q))
    (hit : joinReplies left right = some b) : b = true ↔ P ∧ Q := by
  rcases left with _ | (_ | _) <;> rcases right with _ | (_ | _) <;>
    simp_all [joinReplies]

def solveInner (p : Plan) (inside : Closed) : Option Bool :=
  combine ((differences p).map fun extra => Feedback.decide (attach inside extra))

theorem solveInner_exact {p : Plan} {inside : Closed} {b : Bool}
    (found : solveInner p inside = some b) :
    b = true ↔ ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach inside (select p.2.1 k)) := by
  constructor
  · intro yes
    obtain ⟨extra,used,reply⟩ := List.mem_map.mp ((combine_exact found).mp yes)
    obtain ⟨k,chosen,rfl⟩ := (differences_exact ..).mp used
    exact ⟨k,chosen,(Feedback.decide_exact reply).mp rfl⟩
  · rintro ⟨k,used,good⟩
    have posted := (differences_exact p (select p.2.1 k)).mpr ⟨k,used,rfl⟩
    cases reply : Feedback.decide (attach inside (select p.2.1 k)) with
    | none => exact combine_known found (List.mem_map.mpr ⟨_,posted,reply⟩)
    | some b' =>
      have yes := (Feedback.decide_exact reply).mpr good
      exact (combine_exact found).mpr (List.mem_map.mpr ⟨_,posted,yes ▸ reply⟩)

def solveSplit (p : Plan) (part : Split) : Option Bool :=
  let outside := Feedback.decide part.2
  if outside == some false then some false else joinReplies outside (solveInner p part.1)

theorem solveSplit_exact {p : Plan} {part : Split} {b : Bool} (hit : solveSplit p part = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable part.2 ∧
      ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach part.1 (select p.2.1 k)) := by
  let outside := Feedback.decide part.2
  change (if outside == some false then some false else joinReplies outside (solveInner p part.1)) =
    some b at hit
  split at hit
  · rename_i refuted
    rw [← Option.some.inj hit]
    exact iff_of_false Bool.false_ne_true (fun sat =>
      Bool.false_ne_true ((Feedback.decide_exact (beq_iff_eq.mp refuted)).mpr sat.1))
  · exact joinReplies_exact (fun _ h => Feedback.decide_exact h) (fun _ h => solveInner_exact h) hit

def solvePlan (p : Plan) : Option Bool :=
  if p.2.2.isEmpty then some false else solveSplit p (splitCore p (closeCore p.1))

theorem split_plan_exact (p : Plan) :
    (∃ k ∈ p.2.2,(merged p k).Satisfiable) ↔
      AffineClauseVolume.Satisfiable (splitCore p (closeCore p.1)).2 ∧
        ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable
          (attach (splitCore p (closeCore p.1)).1 (select p.2.1 k)) := by
  have branch (k : Keys) (used : k ∈ p.2.2) :
      (merged p k).Satisfiable ↔ AffineClauseVolume.Satisfiable (splitCore p (closeCore p.1)).2 ∧
        AffineClauseVolume.Satisfiable (attach (splitCore p (closeCore p.1)).1 (select p.2.1 k)) :=
    (exists_congr (attach_exact p.1 (select p.2.1 k))).symm.trans (split_sat used)
  constructor
  · rintro ⟨k,used,good⟩
    obtain ⟨outside,inside⟩ := (branch k used).mp good
    exact ⟨outside,k,used,inside⟩
  · rintro ⟨outside,k,used,inside⟩
    exact ⟨k,used,(branch k used).mpr ⟨outside,inside⟩⟩

theorem solvePlan_exact {p : Plan} {b : Bool} (hit : solvePlan p = some b) :
    b = true ↔ ∃ k ∈ p.2.2,(merged p k).Satisfiable := by
  unfold solvePlan at hit
  split at hit
  · rename_i noBranches
    rw [← Option.some.inj hit]
    have empty : p.2.2 = [] := List.isEmpty_iff.mp noBranches
    simp only [empty,List.not_mem_nil,false_and,exists_false,Bool.false_eq_true,iff_self]
  · exact (solveSplit_exact hit).trans (split_plan_exact p).symm

def run (q : Query) : Option Bool := if valid q.1 then solvePlan (makePlan q) else none

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ ∃ a : Assignment,inputModels q a := by
  unfold run at hit
  split at hit
  · rename_i checked
    exact (solvePlan_exact hit).trans ((jobs_exact checked).trans (plan_exact q)).symm
  · contradiction

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
