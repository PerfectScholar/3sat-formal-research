
import K33Coverage

namespace CanonicalResidual.Coverage.K33

open ConflictTransversal

abbrev Edge := Vertex × Vertex

/-- Use the edge color exactly on the two endpoint rows, and distinct spare
colors on the remaining left and right rows. -/
def edgeWitness (e : Edge) (v : Vertex) : Bool :=
  let c := e.1.2
  let chosen := if v.1 == e.1.1 || v.1 == e.2.1 then c
    else if v.1 < 3 then (c+1)%3 else (c+2)%3
  v.2 == chosen

private def auditOne (e : Edge) : Bool :=
  graph.1.all (fun B => (B.filter (edgeWitness e)).length == 1) &&
  edgeWitness e e.1 && edgeWitness e e.2 &&
  graph.2.all (fun k => k == e || !(edgeWitness e k.1 && edgeWitness e k.2))

private theorem audited : graph.2.all auditOne = true := by decide +native

theorem every_edge_essential {e : Edge} (used : e ∈ graph.2) :
    (∀ B ∈ graph.1, (B.filter (edgeWitness e)).length = 1) ∧
    Meets (edgeWitness e) graph.1 ∧
    ¬ Independent (edgeWitness e) graph.2 ∧
    ∀ keep : List Edge, keep ⊆ graph.2 → e ∉ keep → Independent (edgeWitness e) keep := by
  have check := List.all_eq_true.mp audited e used
  simp only [auditOne,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at check
  rcases check with ⟨⟨⟨one,selectL⟩,selectR⟩,rest⟩
  refine ⟨one,?_,?_,?_⟩
  · intro B inB
    have n := one B inB
    have nonempty : B.filter (edgeWitness e) ≠ [] := by
      intro empty
      simp [empty] at n
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨v,(List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
  · intro good
    exact Bool.false_ne_true ((good e used selectL).symm.trans selectR)
  · intro keep sub absent k inKeep yes
    have ok := rest k (sub inKeep)
    have apart : k ≠ e := fun eq => absent (eq ▸ inKeep)
    simpa [apart,yes] using ok

end CanonicalResidual.Coverage.K33

#print axioms CanonicalResidual.Coverage.K33.every_edge_essential
