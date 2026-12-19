import ResidualNAEWireGadget
import Mathlib.Data.List.Enum

namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open scoped BigOperators

def slotRow (i : Nat) : List Nat := [slotName (3*i),slotName (3*i+1),slotName (3*i+2)]

def baseRows (f : CNF Nat) : Rows := f.zipIdx.map fun r => slotRow r.2

def rowWires (p : Clause Nat × Nat) : List Wire :=
  [(3*p.2,(p.1.getD 0 (0,false)).1),
   (3*p.2+1,(p.1.getD 1 (0,false)).1),
   (3*p.2+2,(p.1.getD 2 (0,false)).1)]

def wires (f : CNF Nat) : List Wire := f.zipIdx.flatMap rowWires

def wiredRows {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat) : Rows :=
  baseRows f ++ (wires f).flatMap (wireRows g)

theorem mem_baseRows {f : CNF Nat} {r : List Nat} :
    r ∈ baseRows f ↔ ∃ p ∈ f.zipIdx, slotRow p.2 = r := List.mem_map

theorem wire_slot {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) (j : Nat)
    (hj : j < 3) : (3*p.2+j,(p.1.getD j (0,false)).1) ∈ wires f := by
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  interval_cases j <;> simp [rowWires]

theorem wires_unique (f : CNF Nat) : ((wires f).map Prod.fst).Nodup := by
  rw [wires,List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro p _
    change [3*p.2,3*p.2+1,3*p.2+2].Nodup
    simp
  · have slots : f.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      have indices : (f.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      simpa only [List.Nodup,List.pairwise_map] using indices
    apply slots.imp
    intro p q neq
    rw [Function.onFun,List.disjoint_left]
    intro i hp hq
    change i ∈ [3*p.2,3*p.2+1,3*p.2+2] at hp
    change i ∈ [3*q.2,3*q.2+1,3*q.2+2] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
    omega

theorem slotRow_shape (i : Nat) : (slotRow i).length = 3 ∧ (slotRow i).Nodup := by
  simp [slotRow,slot_injective.eq_iff]

theorem wireRows_shape {limit : Nat} (g : EqualityGadget limit) (w : Wire) {r : List Nat}
    (hr : r ∈ wireRows g w) : r.length = 3 ∧ r.Nodup := by
  obtain ⟨r,source,rfl⟩ := List.mem_map.mp hr
  obtain ⟨len,unique⟩ := g.rowShape r source
  exact ⟨by simpa using len,unique.map (placed_injective g w)⟩

theorem wiredRows_shape {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat) {r : List Nat}
    (hr : r ∈ wiredRows g f) : r.length = 3 ∧ r.Nodup := by
  rcases List.mem_append.mp hr with base | attach
  · obtain ⟨p,_,rfl⟩ := mem_baseRows.mp base
    exact slotRow_shape _
  · obtain ⟨w,_,edge⟩ := List.mem_flatMap.mp attach
    exact wireRows_shape g w edge

theorem uniform_of_rows {rs : Rows} (shape : ∀ r ∈ rs, r.length = 3 ∧ r.Nodup) :
    ThreeUniform (edgesOf rs) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
  rw [List.toFinset_card_of_nodup (shape r hr).2,(shape r hr).1]

theorem slot_mem_index {i x : Nat} (hx : x ∈ (slotRow i).toFinset) :
    ∃ n, 3*i ≤ n ∧ n < 3*i+3 ∧ x = slotName n := by
  simp only [slotRow,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact ⟨_,by omega,by omega,rfl⟩

theorem base_uniform (f : CNF Nat) : ThreeUniform (edgesOf (baseRows f)) := by
  apply uniform_of_rows
  intro r hr
  obtain ⟨p,_,rfl⟩ := mem_baseRows.mp hr
  exact slotRow_shape _

theorem base_expands (f : CNF Nat) (limit : Nat) : LargeUnions (edgesOf (baseRows f)) limit := by
  intro selected sub live _
  have apart : (selected : Set (Finset Nat)).PairwiseDisjoint id := by
    intro e he q hq ne
    obtain ⟨r,hrBase,er⟩ := mem_edgesOf.mp (sub he)
    obtain ⟨s,hsBase,es⟩ := mem_edgesOf.mp (sub hq)
    subst e q
    obtain ⟨p,_,rfl⟩ := mem_baseRows.mp hrBase
    obtain ⟨w,_,rfl⟩ := mem_baseRows.mp hsBase
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,il,iu,eqi⟩ := slot_mem_index hx
    obtain ⟨j,jl,ju,eqj⟩ := slot_mem_index hy
    have eq := slot_injective (eqi.symm.trans eqj)
    have same : p.2 = w.2 := by omega
    exact ne (by rw [same])
  rw [Finset.card_biUnion apart]
  have footprints : (∑ e ∈ selected, (id e).card) = 3*selected.card := by
    change (∑ e ∈ selected, e.card) = 3*selected.card
    rw [Finset.sum_congr rfl (fun e he => base_uniform f e (sub he))]
    simp [Nat.mul_comm]
  rw [footprints]
  have := Finset.card_pos.mpr live
  omega

theorem mem_row_vertices {rs : Rows} {x : Nat} :
    x ∈ (edgesOf rs).biUnion id ↔ ∃ r ∈ rs, x ∈ r := by
  constructor
  · intro hx
    obtain ⟨e,he,seen⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
    exact ⟨r,hr,List.mem_toFinset.mp seen⟩
  · rintro ⟨r,hr,seen⟩
    exact Finset.mem_biUnion.mpr ⟨r.toFinset,mem_edgesOf.mpr ⟨r,hr,rfl⟩,List.mem_toFinset.mpr seen⟩

theorem wire_vertex {limit : Nat} (g : EqualityGadget limit) (w : Wire) {x : Nat}
    (seen : x ∈ (edgesOf (wireRows g w)).biUnion id) :
    x = rootName w.2 ∨ x = slotName w.1 ∨ ∃ v, x = auxName w.1 v := by
  obtain ⟨r,hr,hx⟩ := mem_row_vertices.mp seen
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  by_cases a : v = g.portA
  · subst v
    exact Or.inl (placed_A g w)
  by_cases b : v = g.portB
  · subst v
    exact Or.inr (Or.inl (placed_B g w))
  · exact Or.inr (Or.inr ⟨v,by simp [placedName,wireTag,auxName,a,b]⟩)

private theorem aux_unseen {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (rest : List Wire) {i v : Nat} (fresh : i ∉ rest.map Prod.fst) :
    auxName i v ∉ (edgesOf (baseRows f ++ rest.flatMap (wireRows g))).biUnion id := by
  intro seen
  obtain ⟨r,hr,hx⟩ := mem_row_vertices.mp seen
  rcases List.mem_append.mp hr with base | added
  · obtain ⟨p,_,rfl⟩ := mem_baseRows.mp base
    obtain ⟨j,_,_,eq⟩ := slot_mem_index (List.mem_toFinset.mpr hx)
    have same := code_injective eq
    simp at same
  · obtain ⟨w,hw,inside⟩ := List.mem_flatMap.mp added
    rcases wire_vertex g w (mem_row_vertices.mpr ⟨r,inside,hx⟩) with root | slot | ⟨u,aux⟩
    · have impossible := code_injective root
      contradiction
    · have impossible := code_injective slot
      simp at impossible
    · have same := (Prod.mk.inj (Sum.inr.inj (code_injective aux))).1
      exact fresh (same.symm ▸ List.mem_map_of_mem hw)

private theorem attach_expands {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (ws : List Wire) (unique : (ws.map Prod.fst).Nodup) :
    LargeUnions (edgesOf (baseRows f ++ ws.flatMap (wireRows g))) limit := by
  induction ws with
  | nil => simpa using base_expands f limit
  | cons w rest ih =>
    obtain ⟨fresh,other⟩ := List.nodup_cons.mp unique
    let prior := edgesOf (baseRows f ++ rest.flatMap (wireRows g))
    have priorWide : ThreeUniform prior := by
      apply uniform_of_rows
      intro r hr
      rcases List.mem_append.mp hr with base | add
      · obtain ⟨p,_,rfl⟩ := mem_baseRows.mp base
        exact slotRow_shape _
      · obtain ⟨x,_,h⟩ := List.mem_flatMap.mp add
        exact wireRows_shape g x h
    have cover : prior.biUnion id ∩ (edgesOf (wireRows g w)).biUnion id ⊆
        g.deleted.image (placedName g w) := by
      intro x hx
      obtain ⟨old,new⟩ := Finset.mem_inter.mp hx
      rcases wire_vertex g w new with rfl | rfl | ⟨v,rfl⟩
      · exact Finset.mem_image.mpr ⟨g.portA,g.portA_mem,placed_A g w⟩
      · exact Finset.mem_image.mpr ⟨g.portB,g.portB_mem,placed_B g w⟩
      · exact (aux_unseen g f rest fresh old).elim
    have fused := largeUnions_glue_deleted priorWide
      (rename_uniform g.uniform (placed_injective g w))
      (Finset.mem_image.mpr ⟨g.deleted,g.present,rfl⟩) (ih other)
      (rename_expands g.expands (placed_injective g w)) (by rwa [← wireEdges] )
    rw [← wireEdges] at fused
    simpa only [List.flatMap_cons,edgesOf_append,prior,Finset.union_assoc,Finset.union_comm,
      Finset.union_left_comm] using fused

theorem wired_expands {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat) :
    LargeUnions (edgesOf (wiredRows g f)) limit := attach_expands g f (wires f) (wires_unique f)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.wired_expands
#print axioms CanonicalResidual.NAE.wiredRows_shape
