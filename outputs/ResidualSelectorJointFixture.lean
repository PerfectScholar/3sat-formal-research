import ResidualSelectorJointSubset

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

private def one : CNF Nat := [[(0,true)]]
private def oneBlock : Clause Nat × Nat := ([(0,true)],0)
private def two : CNF Nat := [link oneBlock 0,link oneBlock 1]
private def three : CNF Nat := links oneBlock

theorem completion_changes_projection :
    source (fromLinks (one,two)) = [] ∧ source (fromLinks (one,three)) = one := by
  decide +kernel

theorem three_links_can_entail_a_new_pin :
    (∀ a : Assignment, (encode one).1.Holds a → three.eval a = true → a (original 0) = true) ∧
    (∃ a : Assignment, (encode one).1.Holds a ∧ a (original 0) = false) := by
  have sub : three ⊆ (encode one).2 := by
    intro c hc
    simpa [encode,one,three,oneBlock] using hc
  have valid : ∀ c ∈ one, 0 < c.length ∧ c.length ≤ 3 := by simp [one]
  refine ⟨(original_consequences sub valid (fun a => a 0 = true)).mpr ?_,?_⟩
  · intro a yes
    rw [completion_changes_projection.2] at yes
    simpa [one,CNF.eval_cons,Clause.eval_cons,Literal.eval] using yes
  · obtain ⟨a,h,_,value⟩ := selector_original_square one 0 0 0 (by decide) false false
    exact ⟨a,h,value⟩

private def incompatible : CNF Nat := [[(0,true)],[(0,false)]]
private def missing := (incompatible,[(true,true,true),(true,true,false)])
private def all := (incompatible,[(true,true,true),(true,true,true)])

theorem one_missing_link_changes_consequences : source missing = one ∧ source all = incompatible ∧
    (query missing).2.length = 5 ∧ (query all).2.length = 6 := by decide +kernel

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.Fixture.three_links_can_entail_a_new_pin
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.Fixture.one_missing_link_changes_consequences
