import ResidualTransversalPaddingShape
import Mathlib.Combinatorics.Hall.Finite

/-! Pick from a different conflict component for every block. -/
namespace CanonicalResidual.ConflictTransversal.ComponentHall

open CanonicalResidual.ConflictTransversal
open scoped BigOperators

private theorem reverse_reach {edges : List (V × V)} {x y : V}
    (path : Relation.ReflTransGen (Adjacent edges) x y) : Relation.ReflTransGen (Adjacent edges) y x := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (r := Adjacent edges) (Or.symm step)).trans ih

private def componentSetoid (g : Instance V) : Setoid V where
  r := Relation.ReflTransGen (Adjacent g.2)
  iseqv := ⟨fun _ => .refl,fun h => reverse_reach h,fun h k => h.trans k⟩

private def componentOf (g : Instance V) (v : V) : Quotient (componentSetoid g) :=
  Quotient.mk (componentSetoid g) v

private theorem closed_reach {g : Instance V} {C : List V}
    (closed : ∀ x ∈ C, ∀ y, Adjacent g.2 x y → y ∈ C) {x y : V}
    (start : x ∈ C) (path : Relation.ReflTransGen (Adjacent g.2) x y) : y ∈ C := by
  induction path with
  | refl => exact start
  | tail _ step ih => exact closed _ ih _ step

private theorem components_capacity (g : Instance V) (n : Nat) (small : Padding.ComponentsAtMost g n)
    [DecidableEq V] [DecidableEq (Quotient (componentSetoid g))] (vertices : Finset V) :
    vertices.card ≤ n * (vertices.image (componentOf g)).card := by
  have bound (component : Quotient (componentSetoid g)) (visible : component ∈ vertices.image (componentOf g)) :
      (vertices.filter (fun v => componentOf g v = component)).card ≤ n := by
    obtain ⟨origin,_,originOf⟩ := Finset.mem_image.mp visible
    obtain ⟨C,start,size,closed⟩ := small origin
    have subset : vertices.filter (fun v => componentOf g v = component) ⊆ C.toFinset := by
      intro v inFiber
      have here := (Finset.mem_filter.mp inFiber).2
      have path : Relation.ReflTransGen (Adjacent g.2) origin v := Quotient.exact (originOf.trans here.symm)
      exact List.mem_toFinset.mpr (closed_reach closed start path)
    exact ((Finset.card_le_card subset).trans (List.toFinset_card_le C)).trans size
  calc
    vertices.card = ∑ c ∈ vertices.image (componentOf g),
        (vertices.filter (fun v => componentOf g v = c)).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _c ∈ vertices.image (componentOf g), n := Finset.sum_le_sum bound
    _ = n * (vertices.image (componentOf g)).card := by simp [Nat.mul_comm]

theorem independentTransversal_of_components (g : Instance V) (n : Nat) (positive : 0 < n)
    (width : ∀ B ∈ g.1, B.length = n) (partition : g.1.flatten.Nodup)
    (loopless : ∀ v, (v,v) ∉ g.2) (small : Padding.ComponentsAtMost g n) : HasTransversal g := by
  classical
  let row (i : Fin g.1.length) := (g.1[i.val]).toFinset
  let options (i : Fin g.1.length) := (row i).image (componentOf g)
  have each := (List.nodup_flatten.mp partition).1
  have disjoint := (List.nodup_flatten.mp partition).2
  have rowCard (i : Fin g.1.length) : (row i).card = n :=
    (List.toFinset_card_of_nodup (each _ (List.getElem_mem i.isLt))).trans (width _ (List.getElem_mem i.isLt))
  have rowDisjoint {i j : Fin g.1.length} (different : i ≠ j) : Disjoint (row i) (row j) := by
    have both : List.Disjoint g.1[i.val] g.1[j.val] := by
      rcases lt_or_gt_of_ne different with left | right
      · exact (List.pairwise_iff_getElem.mp disjoint) _ _ i.isLt j.isLt left
      · exact ((List.pairwise_iff_getElem.mp disjoint) _ _ j.isLt i.isLt right).symm
    apply Finset.disjoint_left.mpr
    intro a left right
    exact (List.disjoint_left.mp both) (List.mem_toFinset.mp left) (List.mem_toFinset.mp right)
  have hall (T : Finset (Fin g.1.length)) : T.card ≤ (T.biUnion options).card := by
    let vertices := T.biUnion row
    have total : vertices.card = n * T.card := by
      change (T.biUnion row).card = _
      rw [Finset.card_biUnion (fun _ _ _ _ different => rowDisjoint different)]
      simp [rowCard,Nat.mul_comm]
    have image : vertices.image (componentOf g) = T.biUnion options := by
      ext c
      constructor
      · intro used
        obtain ⟨v,here,rfl⟩ := Finset.mem_image.mp used
        obtain ⟨i,inT,inRow⟩ := Finset.mem_biUnion.mp here
        exact Finset.mem_biUnion.mpr ⟨i,inT,Finset.mem_image.mpr ⟨v,inRow,rfl⟩⟩
      · intro used
        obtain ⟨i,inT,inside⟩ := Finset.mem_biUnion.mp used
        obtain ⟨v,inRow,rfl⟩ := Finset.mem_image.mp inside
        exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨i,inT,inRow⟩,rfl⟩
    have bound := components_capacity g n small vertices
    rw [total,image] at bound
    exact Nat.le_of_mul_le_mul_left bound positive
  obtain ⟨component,unique,within⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have representatives (i : Fin g.1.length) : ∃ v ∈ row i, componentOf g v = component i :=
    Finset.mem_image.mp (within i)
  choose pick used belongs using representatives
  let selected (v : V) := decide (∃ i : Fin g.1.length, pick i = v)
  refine ⟨selected,?_,?_⟩
  · intro B inGraph
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp inGraph
    let j : Fin g.1.length := ⟨i,hi⟩
    exact ⟨pick j,List.mem_toFinset.mp (used j),decide_eq_true ⟨j,rfl⟩⟩
  · intro e inEdges left
    apply Bool.eq_false_iff.mpr
    intro right
    obtain ⟨i,hi⟩ := of_decide_eq_true left
    obtain ⟨j,hj⟩ := of_decide_eq_true right
    have edgeSame : componentOf g e.1 = componentOf g e.2 :=
      Quotient.sound (Relation.ReflTransGen.single (r := Adjacent g.2) (Or.inl inEdges))
    have compEq : componentOf g (pick i) = componentOf g (pick j) := by simpa only [hi,hj] using edgeSame
    have sameIndex := unique ((belongs i).symm.trans (compEq.trans (belongs j)))
    subst j
    have endpoints := hi.symm.trans hj
    have sameEdge : e = (e.1,e.1) := Prod.ext rfl endpoints.symm
    exact loopless e.1 (sameEdge ▸ inEdges)

end CanonicalResidual.ConflictTransversal.ComponentHall

#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.independentTransversal_of_components
