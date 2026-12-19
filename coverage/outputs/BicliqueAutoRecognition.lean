
import BicliqueAuto

namespace CanonicalResidual.Coverage.BicliqueAuto

open Cslib.Logic.PL

theorem key_symm (u v : Nat) : key u v = key v u := by
  unfold key
  split <;> split <;> first | rfl | congr 1 <;> omega

private theorem key_id (u v : Nat) : key (key u v).1 (key u v).2 = key u v := by
  by_cases h : u ≤ v
  · simp [key,h]
  · have j : v ≤ u := by omega
    simp [key,h,j]

theorem keys_canonical {f : CNF Nat} {e : Edge} (he : e ∈ keys f) : key e.1 e.2 = e := by
  obtain ⟨r,_,hit⟩ := List.mem_filterMap.mp he
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨v,c⟩,_ | ⟨x,xs⟩⟩⟩
  · contradiction
  · cases b <;> contradiction
  · cases b <;> cases c <;> simp only [read,Option.some.injEq] at hit
    all_goals first | contradiction | (subst e; exact key_id u v)
  · cases b <;> cases c <;> contradiction

private theorem edge_in_ends {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es := by
  exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,he,by simp⟩),
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,he,by simp⟩)⟩

private theorem edge_in_sides {es : List Edge} {e : Edge} (he : e ∈ es)
    (canon : key e.1 e.2 = e) : e.1 ∈ near es e.2 ∧ e.2 ∈ near es e.1 := by
  have sides := edge_in_ends he
  exact ⟨List.mem_filter.mpr ⟨sides.1,List.contains_iff_mem.mpr ((key_symm e.1 e.2).symm ▸ (canon.symm ▸ he))⟩,
    List.mem_filter.mpr ⟨sides.2,List.contains_iff_mem.mpr (canon.symm ▸ he)⟩⟩

private theorem oriented_edges (l r : List Nat) (e : Edge) :
    e ∈ edgeKeys (orient l r) ↔ ∃ u ∈ l, ∃ v ∈ r, key u v = e := by
  unfold orient
  split
  · simp [edgeKeys,List.mem_flatMap,List.mem_map]
  · simp only [edgeKeys,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨v,hv,u,hu,h⟩
      exact ⟨u,hu,v,hv,(key_symm u v).trans h⟩
    · rintro ⟨u,hu,v,hv,h⟩
      exact ⟨v,hv,u,hu,(key_symm v u).trans h⟩

theorem proposed_edge_iff (es : List Edge) (e : Edge) :
    e ∈ allKeys (propose es) ↔
      ∃ x ∈ es, ∃ u ∈ near es x.2, ∃ v ∈ near es x.1, key u v = e := by
  constructor
  · intro h
    obtain ⟨lane,seen,used⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
    exact ⟨x,hx,(oriented_edges _ _ _).mp used⟩
  · rintro ⟨x,hx,paired⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem hx),
      (oriented_edges _ _ _).mpr paired⟩

def Rectangular (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ l ∈ near es e.2, ∀ r ∈ near es e.1, key l r ∈ es

/-- The neighborhood proposals never drop a source edge. Their entire edge
audit passes exactly if every local rectangle is already present. -/
theorem edge_audit_exact (f : CNF Nat) :
    sameKeys (keys f) (allKeys (propose (keys f))) = true ↔ Rectangular (keys f) := by
  let es := keys f
  change sameKeys es (allKeys (propose es)) = true ↔ Rectangular es
  simp only [sameKeys,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨_,sub⟩ x hx l hl r hr
    exact sub _ ((proposed_edge_iff es _).mpr ⟨x,hx,l,hl,r,hr,rfl⟩)
  · intro rect
    refine ⟨fun e he => ?_,fun e he => ?_⟩
    · have canon := keys_canonical he
      have ends := edge_in_sides he canon
      exact (proposed_edge_iff es e).mpr ⟨e,he,e.1,ends.1,e.2,ends.2,canon⟩
    · obtain ⟨x,hx,l,hl,r,hr,rfl⟩ := (proposed_edge_iff es e).mp he
      exact rect x hx l hl r hr

end CanonicalResidual.Coverage.BicliqueAuto

#print axioms CanonicalResidual.Coverage.BicliqueAuto.edge_audit_exact
