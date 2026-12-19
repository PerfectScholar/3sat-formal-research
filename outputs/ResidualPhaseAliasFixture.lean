import ResidualPhaseAliasRun
import ResidualPhaseBucketFixture

/-! Test automatic signed substitution and an obstruction to any single signed representative. -/
namespace CanonicalResidual.PhaseJoin.Alias

open Cslib.Logic.PL
open Bucket (Query names factorNames)

private def mix (i j : Nat) : Network :=
  let phase := (i % 2 == 1) ^^ (j % 2 == 1)
  [frameOfRow [(i,false),(j,!phase)],frameOfRow [(j,phase),(i,true)]]

def denseMixed (n : Nat) : Network :=
  (List.range n).flatMap fun i => ((List.range i).flatMap (mix i))

theorem dense_bucket_refuses : Bucket.step 0 (denseMixed 5,4) = none := by decide +kernel

theorem dense_signed_moves : (find (denseMixed 5,4)).isSome = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem dense_decision : solve 0 (denseMixed 5) = some true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem dense_contradiction : solve 0 (frameOfRow [(0,false)] :: frameOfRow [(1,false)] :: denseMixed 5) = some false := by
  decide +kernel

theorem clique_singleton_model (n p : Nat) : eval (Bucket.clique n) (fun v => v == p) = true := by
  apply List.all_eq_true.mpr
  intro f seen
  obtain ⟨i,_,hits⟩ := List.mem_flatMap.mp seen
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hits
  have apart : j ≠ i := by simpa using (List.mem_filter.mp hj).2
  change evalFactor (frameOfRow [(i,false),(j,false)]) (fun v => v == p) = true
  by_cases hi : i = p
  · have off : j ≠ p := fun h => apart (h.trans hi.symm)
    simp [evalFactor,frameOfRow,CNF.eval,Clause.eval,Literal.eval,hi,off]
  · simp [evalFactor,frameOfRow,CNF.eval,Clause.eval,Literal.eval,hi]

private theorem clique_range {n w : Nat} (live : w ∈ names (Bucket.clique n)) : w < n := by
  obtain ⟨f,seen,inside⟩ := Bucket.mem_names.mp live
  obtain ⟨i,hi,hits⟩ := List.mem_flatMap.mp seen
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hits
  change w ∈ factorNames (frameOfRow [(i,false),(j,false)]) at inside
  have sides : w = i ∨ w = j := by simpa [factorNames,frameOfRow,CNF.vars] using inside
  rcases sides with rfl | rfl
  · exact List.mem_range.mp hi
  · exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem clique_no_signed_relation (n v w : Nat) (off : w ≠ v) (flip : Bool) :
    ∃ a : Nat → Bool, eval (Bucket.clique n) a = true ∧ a v ≠ (a w ^^ flip) := by
  cases flip
  · exact ⟨_,clique_singleton_model n v,by simp [off]⟩
  · exact ⟨_,Bucket.clique_all_false n,by decide⟩

theorem clique_no_alias (n v : Nat) : find (Bucket.clique n,v) = none := by
  cases h : find (Bucket.clique n,v) with
  | none => rfl
  | some t =>
    have known := find_witnessed h
    obtain ⟨a,model,fails⟩ := clique_no_signed_relation n v t.1 (witnessed_lt known).ne t.2
    exact (fails (witnessed_forces known model)).elim

theorem clique_no_move {n k : Nat} (large : k+1 < n) : pick k (Bucket.clique n) = none := by
  cases h : pick k (Bucket.clique n) with
  | none => rfl
  | some v =>
    have live := clique_range (List.mem_of_find?_eq_some h)
    have good := List.find?_some (p := fun v => (step k (Bucket.clique n,v)).isSome) h
    have blocked := Bucket.clique_no_first_pivot large live
    simp [step,clique_no_alias,blocked] at good

theorem clique_no_decision {n k : Nat} (large : k+1 < n) : solve k (Bucket.clique n) = none := by
  have live : names (Bucket.clique n) ≠ [] := by
    intro empty
    have boundaryEmpty : Bucket.boundary (Bucket.clique n,0) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v seen
      have present := Bucket.boundary_live seen
      simp [empty] at present
    have low := Bucket.clique_boundary_lower (n := n) (v := 0) (by omega)
    simp only [boundaryEmpty,List.length_nil] at low
    omega
  have blocked : advance k (some (Bucket.clique n)) = none := by
    simp [advance,next,List.isEmpty_iff,live,clique_no_move large]
  have stays (i : Nat) : (advance k)^[i] none = none := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
  obtain ⟨i,rounds⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun zero => live (List.length_eq_zero_iff.mp zero))
  unfold solve run
  rw [rounds,Function.iterate_succ_apply,blocked,stays]
  rfl

end CanonicalResidual.PhaseJoin.Alias

#print axioms CanonicalResidual.PhaseJoin.Alias.dense_decision
#print axioms CanonicalResidual.PhaseJoin.Alias.dense_contradiction
#print axioms CanonicalResidual.PhaseJoin.Alias.clique_no_signed_relation
#print axioms CanonicalResidual.PhaseJoin.Alias.clique_no_move
#print axioms CanonicalResidual.PhaseJoin.Alias.clique_no_decision
