import ResidualMonotoneSelectorAffineInterface
import ResidualMonotoneSelectorBoundarySolve

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.PhaseJoin

set_option maxRecDepth 8500
set_option maxHeartbeats 2650000

def solveClosed (p : Plan) (c : Closed) : Option Bool :=
  Boundary.solveSplit p (splitCore p (observe p c))

theorem projected_split_exact (p : Plan) (c : Closed) :
    (∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach c (select p.2.1 k))) ↔
      AffineClauseVolume.Satisfiable (splitCore p (observe p c)).2 ∧
        ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable
          (attach (splitCore p (observe p c)).1 (select p.2.1 k)) := by
  have vary (k : Keys) (used : k ∈ p.2.2) :
      AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) ↔
        AffineClauseVolume.Satisfiable (splitCore p (observe p c)).2 ∧
          AffineClauseVolume.Satisfiable (attach (splitCore p (observe p c)).1 (select p.2.1 k)) :=
    (observe_branch_sat used).symm.trans (split_sat used)
  constructor
  · rintro ⟨k,used,model⟩
    obtain ⟨outside,inside⟩ := (vary k used).mp model
    exact ⟨outside,k,used,inside⟩
  · rintro ⟨outside,k,used,inside⟩
    exact ⟨k,used,(vary k used).mpr ⟨outside,inside⟩⟩

theorem solveClosed_exact {p : Plan} {c : Closed} {b : Bool} (hit : solveClosed p c = some b) :
    b = true ↔ ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) :=
  (Boundary.solveSplit_exact hit).trans (projected_split_exact p c).symm

def solvePlan (p : Plan) : Option Bool :=
  if p.2.2.isEmpty then some false else solveClosed p (closeCore p.1)

theorem solvePlan_exact {p : Plan} {b : Bool} (hit : solvePlan p = some b) :
    b = true ↔ ∃ k ∈ p.2.2,(merged p k).Satisfiable := by
  unfold solvePlan at hit
  split at hit
  · rename_i empty
    rw [← Option.some.inj hit, List.isEmpty_iff.mp empty]
    simp
  · rw [solveClosed_exact hit]
    exact exists_congr (fun k => and_congr_right (fun _ =>
      exists_congr (attach_exact p.1 (select p.2.1 k))))

def run (q : Query) : Option Bool := if valid q.1 then solvePlan (makePlan q) else none

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ ∃ a : Assignment,inputModels q a := by
  unfold run at hit
  split at hit
  · rename_i checked
    exact (solvePlan_exact hit).trans ((jobs_exact checked).trans (plan_exact q)).symm
  · contradiction

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
