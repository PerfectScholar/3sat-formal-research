
import BicliqueAutoRecognition

namespace CanonicalResidual.Coverage.BicliqueAuto

open Cslib.Logic.PL BicliqueBatch

def Link (es : List Edge) (u v : Nat) : Prop := key u v ∈ es

theorem link_comm {es : List Edge} {u v : Nat} : Link es u v ↔ Link es v u := by
  simp only [Link]
  rw [key_symm]

theorem near_exact {es : List Edge} {u v : Nat} : v ∈ near es u ↔ Link es u v := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · intro h
    have e : key u v ∈ es := h
    have ends : v ∈ endpoints es := List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨key u v,e,by unfold key; split <;> simp⟩)
    exact List.mem_filter.mpr ⟨ends,List.contains_iff_mem.mpr e⟩

private theorem rectangle_pair {es : List Edge} (rect : Rectangular es) {u v : Nat}
    (link : Link es u v) {x y : Nat} (hx : x ∈ near es v) (hy : y ∈ near es u) :
    Link es x y := by
  have h : key u v ∈ es := link
  by_cases o : u ≤ v
  · have hv : (u,v) ∈ es := by simpa [key,o] using h
    exact rect (u,v) hv x hx y hy
  · have hv : (v,u) ∈ es := by simpa [key,o] using h
    exact link_comm.mpr (rect (v,u) hv y hy x hx)

theorem same_neighbors {es : List Edge} (rect : Rectangular es) {u v : Nat} (edge : Link es u v)
    {x : Nat} (side : x ∈ near es v) (z : Nat) :
    z ∈ near es x ↔ z ∈ near es u := by
  constructor
  · intro h
    have xv : Link es x v := link_comm.mpr (near_exact.mp side)
    have uv : u ∈ near es v := near_exact.mpr (link_comm.mp edge)
    exact near_exact.mpr (rectangle_pair rect xv uv h)
  · intro h
    exact near_exact.mpr (rectangle_pair rect edge side h)

def NoLoops (es : List Edge) : Prop := ∀ v, ¬ Link es v v

/-- The local rectangle test certifies an entire component, not just the
presence of its four corners. For a non-loop edge the two recovered parts
are disjoint, completely joined, and no vertex has a neighbor outside. -/
theorem exact_parts {es : List Edge} (rect : Rectangular es) (no : NoLoops es)
    {u v : Nat} (edge : Link es u v) :
    u ∈ near es v ∧ v ∈ near es u ∧
    (near es v).Disjoint (near es u) ∧
    (∀ x ∈ near es v, ∀ z, z ∈ near es x ↔ z ∈ near es u) ∧
    (∀ x ∈ near es u, ∀ z, z ∈ near es x ↔ z ∈ near es v) := by
  refine ⟨near_exact.mpr (link_comm.mp edge),near_exact.mpr edge,?_,?_,?_⟩
  · apply List.disjoint_left.mpr
    intro x hl hr
    exact no x (rectangle_pair rect edge hl hr)
  · exact fun _ hx z => same_neighbors rect edge hx z
  · exact fun _ hx z => same_neighbors rect (link_comm.mp edge) hx z

private theorem fold_bound {xs : List Nat} {v : Nat} (h : v ∈ xs) :
    v ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    change v ≤ max x (xs.foldr max 0)
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact (ih ht).trans (Nat.le_max_right _ _)

theorem base_bound {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : v < baseOf f :=
  Nat.lt_succ_of_le (fold_bound used)

private theorem key_names {f : CNF Nat} {e : Edge} (h : e ∈ keys f) :
    e.1 ∈ f.vars ∧ e.2 ∈ f.vars := by
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp h
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨v,c⟩,_ | ⟨x,xs⟩⟩⟩
  · contradiction
  · cases b <;> contradiction
  · cases b <;> cases c <;> simp only [read,Option.some.injEq] at hit
    all_goals first | contradiction | subst e
    have hu : u ∈ f.vars := CNF.mem_vars.mpr ⟨_,hr,false,by simp⟩
    have hv : v ∈ f.vars := CNF.mem_vars.mpr ⟨_,hr,false,by simp⟩
    unfold key
    split
    · exact ⟨hu,hv⟩
    · exact ⟨hv,hu⟩
  · cases b <;> cases c <;> contradiction

private theorem end_names {f : CNF Nat} {v : Nat} (h : v ∈ endpoints (keys f)) :
    v ∈ f.vars := by
  obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact (key_names he).1
  · exact (key_names he).2

theorem proposal_old (f : CNF Nat) : Old (baseOf f) (propose (keys f)) := by
  intro lane hl v hv
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
  rcases e with ⟨u,w⟩
  by_cases side : (near (keys f) w).headD 0 ≤ (near (keys f) u).headD 0 <;>
    simp only [ports,orient,side,ite_true,ite_false] at hv
  all_goals
    rcases List.mem_append.mp hv with ha | hb
    · exact base_bound (end_names (List.mem_filter.mp ha).1)
    · exact base_bound (end_names (List.mem_filter.mp hb).1)

theorem audit_proposal_exact (f : CNF Nat) :
    let g := saved f ++ routed (baseOf f) (propose (keys f))
    audit f (baseOf f) (propose (keys f)) g = true ↔
      Rectangular (keys f) ∧ boundCheck g = true := by
  dsimp only
  have names : f.vars.all (fun v => decide (v < baseOf f)) = true := by
    exact List.all_eq_true.mpr (fun _ h => decide_eq_true (base_bound h))
  have old : oldCheck (baseOf f) (propose (keys f)) = true := by
    exact List.all_eq_true.mpr (fun b hb => List.all_eq_true.mpr
      (fun v hv => decide_eq_true (proposal_old f b hb v hv)))
  simp only [audit,names,old,Bool.and_true,Bool.and_eq_true,edge_audit_exact]

end CanonicalResidual.Coverage.BicliqueAuto

#print axioms CanonicalResidual.Coverage.BicliqueAuto.exact_parts
#print axioms CanonicalResidual.Coverage.BicliqueAuto.audit_proposal_exact

