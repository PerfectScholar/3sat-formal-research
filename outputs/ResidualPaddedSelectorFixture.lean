import ResidualPaddedSelectorSpan

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

private def impossible : CNF Nat := [[(0,true)],[(0,false)]]
private def edgeList : CNF Nat := (encode 6 impossible).2
private def scattered : CNF Nat := edgeList.take 5 ++ (edgeList.drop 6).take 5
private def completedFirst : CNF Nat := edgeList.take 6 ++ (edgeList.drop 6).take 5

theorem projection_by_completed_blocks : scattered.length = 10 ∧ completedFirst.length = 11 ∧
    projected 6 impossible scattered = [] ∧ projected 6 impossible completedFirst = [[(0,true)]] ∧
    projected 6 impossible edgeList = impossible := by
  decide +kernel

private theorem scattered_subset : scattered ⊆ edgeList := by
  intro c hc
  rcases List.mem_append.mp hc with left | right
  · exact (List.take_sublist 5 _).subset left
  · exact (List.drop_sublist 6 _).subset ((List.take_sublist 5 _).subset right)

private theorem scattered_has_spares : Spare 6 impossible scattered := by
  intro p hp
  change p ∈ [([(0,true)],0), ([(0,false)],1)] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨5,by decide,by decide +kernel⟩

theorem scattered_no_new_affine (G : AffineRows.Equations) :
    (∀ a : Assignment, (encode 6 impossible).1.Holds a → scattered.eval a = true → G.Holds a) ↔
      ∀ a : Assignment, (encode 6 impossible).1.Holds a → G.Holds a :=
  spare_blind scattered_subset scattered_has_spares G

theorem retaining_all_links_is_inconsistent : ¬ AffineClauseVolume.Satisfiable (encode 6 impossible) := by
  have valid : ∀ c ∈ impossible, 0 < c.length ∧ c.length ≤ 3 := by
    intro c hc
    simp [impossible] at hc
    rcases hc with rfl | rfl <;> decide
  rintro ⟨a,board,linked⟩
  have sub : edgeList ⊆ (encode 6 impossible).2 := fun _ h => h
  have both := (pointwise (r := 6) (by decide) valid sub (a ∘ sourceVar)).mp ⟨a,rfl,board,linked⟩
  rw [projection_by_completed_blocks.2.2.2.2] at both
  cases h : a (sourceVar 0) <;> simp [impossible,CNF.eval_cons,Clause.eval_cons,Literal.eval,Function.comp_apply,h] at both

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.Fixture.projection_by_completed_blocks
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.Fixture.scattered_no_new_affine
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.Fixture.retaining_all_links_is_inconsistent
