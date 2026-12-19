import ResidualMonotoneSelectorAffineClausePeel
import ResidualMonotoneSelectorAffineInterfaceSolve
import ResidualMonotoneSelectorEntry

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin
open CanonicalResidual.OppositeBinaryBalance (Assignment)

set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

def reduceCore (p : Plan) (c : Closed) : Closed :=
  (c.1,peel (c.1,deltaSeeds p) c.2)

def prepare (p : Plan) (c : Closed) : Closed := observe p (reduceCore p (observe p c))

theorem reduceCore_sat {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2) :
    AffineClauseVolume.Satisfiable (attach (reduceCore p c) (select p.2.1 k)) ↔
      AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) := by
  have clause := peel_context_exact (ctx := (c.1,deltaSeeds p)) (f := c.2) (deltaSeeds_cover chosen)
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,_,_,fit⟩ := (clause a).mp model
    exact ⟨b,fit⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(clause a).mpr ⟨a,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,model⟩⟩

theorem prepare_branch_sat {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2) :
    AffineClauseVolume.Satisfiable (attach (prepare p c) (select p.2.1 k)) ↔
      AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) :=
  (observe_branch_sat chosen).trans ((reduceCore_sat chosen).trans (observe_branch_sat chosen))

theorem prepare_rows_sublist (p : Plan) (c : Closed) : (prepare p c).2.Sublist c.2 :=
  rounds_sublist _ _ _

theorem prepare_boundary_shrinks (p : Plan) (c : Closed) :
    reachable (prepare p c) (deltaSeeds p) ⊆ reachable (observe p c) (deltaSeeds p) := by
  have reduction : reachable (reduceCore p (observe p c)) (deltaSeeds p) ⊆
      reachable (observe p c) (deltaSeeds p) := by
    apply reachable_least (reachable_contains (observe p c) (deltaSeeds p))
    have sub : supports (reduceCore p (observe p c)) ⊆ supports (observe p c) := by
      intro row used
      rcases List.mem_append.mp used with affine | ordinary
      · exact List.mem_append_left _ affine
      · obtain ⟨clause,member,rfl⟩ := List.mem_map.mp ordinary
        exact List.mem_append_right _ (List.mem_map_of_mem ((prepare_rows_sublist p c).subset member))
    exact fun row used => reachable_closed (observe p c) (deltaSeeds p) row (sub used)
  exact fun _ used => reduction (observed_boundary_shrinks p (reduceCore p (observe p c)) used)

def solveClosed (p : Plan) (c : Closed) : Option Bool :=
  Boundary.solveSplit p (splitCore p (prepare p c))

theorem solveClosed_exact {p : Plan} {c : Closed} {b : Bool} (hit : solveClosed p c = some b) :
    b = true ↔ ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) := by
  have join := Boundary.solveSplit_exact hit
  have con : (∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach (prepare p c) (select p.2.1 k))) ↔
      AffineClauseVolume.Satisfiable (splitCore p (prepare p c)).2 ∧
        ∃ k ∈ p.2.2,AffineClauseVolume.Satisfiable (attach (splitCore p (prepare p c)).1 (select p.2.1 k)) := by
    constructor
    · rintro ⟨k,chosen,model⟩
      obtain ⟨outside,inside⟩ := (split_sat chosen).mp model
      exact ⟨outside,k,chosen,inside⟩
    · rintro ⟨outside,k,chosen,inside⟩
      exact ⟨k,chosen,(split_sat chosen).mpr ⟨outside,inside⟩⟩
  exact join.trans (con.symm.trans
    (exists_congr (fun k => and_congr_right (fun used => prepare_branch_sat used))))

def solvePlan (p : Plan) : Option Bool :=
  if p.2.2.isEmpty then some false else solveClosed p (closeCore p.1)

theorem solvePlan_exact {p : Plan} {b : Bool} (hit : solvePlan p = some b) :
    b = true ↔ ∃ k ∈ p.2.2,(merged p k).Satisfiable := by
  unfold solvePlan at hit
  split at hit
  · rename_i empty
    rw [← Option.some.inj hit,List.isEmpty_iff.mp empty]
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

def runCNF (q : CNF Nat × Pins) : Option Bool := (fromCNF q.1).bind fun inst => run (inst,q.2)

theorem runCNF_exact {q : CNF Nat × Pins} {b : Bool} (hit : runCNF q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold runCNF at hit
  cases found : fromCNF q.1 with
  | none => simp [found] at hit
  | some inst =>
    rw [found,Option.bind_some] at hit
    exact (run_exact hit).trans (exists_congr (fromCNF_exact found q.2)).symm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

