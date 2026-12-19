
import ResidualChainPrivateMixedOrientationBridge

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image

open Cslib.Logic.PL
open ConflictTransversal (Vertex actual Adjacent edge_iff)
open ConflictTransversal.Orientation (adjacent_exact close root)
open ConflictTransversal.ComponentHall (grow mem_grow)

set_option maxHeartbeats 1300000

abbrev board (f : CNF Nat) := graph (compact f)

theorem demands_image (f : CNF Nat) :
    (board f).1 = (List.range (lengths f).length).map (menu (lengths f) ticket) :=
  form_demands (distinct_names f) (pair_rows f)

theorem edges_image (f : CNF Nat) : (board f).2 =
    (ConflictTransversal.encode f).2.map (fun e => (ticketName e.1,ticketName e.2)) := by
  change (ChainMatching.Resources.collisionTable (compact f)).map endpoints = _
  rw [compact,formula_table (distinct_names f) (pair_rows f)]
  simp only [pairs,List.map_map,Function.comp_def]
  rfl

def originalLit (f : CNF Nat) (x : Nat) : Literal Nat :=
  (actual f (x / 2).unpair).getD (0,false)

theorem original_at {f : CNF Nat} {p : Vertex} {l : Literal Nat} (found : actual f p = some l) :
    originalLit f (ticketName p) = l := by
  have eq : ticketName p / 2 = Nat.pair p.1 p.2 := by unfold ticketName ticket; omega
  simp [originalLit,eq,Nat.unpair_pair,found]

theorem ticket_at_row {f : CNF Nat} {i j : Nat} (hi : i < f.length) (hj : j < f[i].length) :
    actual f (i,j) = some f[i][j] := by
  simp [actual,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]

private theorem to_demand {f : CNF Nat} {p : Vertex} {l : Literal Nat} (atPos : actual f p = some l) :
    ticketName p ∈ (board f).1.flatten := by
  obtain ⟨hi,hj⟩ := actual_bounds atPos
  have index : p.1 < (lengths f).length := by simpa [lengths] using hi
  apply List.mem_flatten.mpr
  refine ⟨menu (lengths f) ticket p.1,?_,?_⟩
  · rw [demands_image]; exact List.mem_map_of_mem (List.mem_range.mpr index)
  · exact List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_range.mpr hj))

theorem demand_vertices {f : CNF Nat} {x : Nat} (hx : x ∈ (board f).1.flatten) :
    ∃ p l, ticketName p = x ∧ actual f p = some l := by
  obtain ⟨d,hd,inside⟩ := List.mem_flatten.mp hx
  rw [demands_image] at hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp inside)
  have row : i < f.length := by simpa [lengths] using List.mem_range.mp hi
  have slot : j < f[i].length := by simpa only [widths row] using List.mem_range.mp hj
  exact ⟨(i,j),_,rfl,ticket_at_row row slot⟩

theorem all_vertices {f : CNF Nat} {x : Nat} :
    x ∈ vertices (board f) ↔ x ∈ (board f).1.flatten := by
  constructor
  · intro inBoard
    rcases List.mem_append.mp (List.mem_dedup.mp inBoard) with before | incident
    · exact before
    · obtain ⟨⟨u,v⟩,he,there⟩ := List.mem_flatMap.mp incident
      rw [edges_image] at he
      obtain ⟨⟨p,q⟩,edge,eq⟩ := List.mem_map.mp he
      cases eq
      obtain ⟨l,m,pl,qm,_,_,_⟩ := edge_iff.mp edge
      simp only [List.mem_cons,List.not_mem_nil,or_false] at there
      rcases there with rfl | rfl
      · exact to_demand pl
      · exact to_demand qm
  · intro used
    exact List.mem_dedup.mpr (List.mem_append_left _ used)

theorem live_iff {f : CNF Nat} {x : Nat} :
    x ∈ vertices (board f) ↔ ∃ p l, ticketName p = x ∧ actual f p = some l := by
  rw [all_vertices]
  exact ⟨demand_vertices,fun ⟨p,l,eq,yes⟩ => eq ▸ to_demand yes⟩

private theorem source_edges_forward {f : CNF Nat} {u v : Nat} (hit : (u,v) ∈ (board f).2) :
    (originalLit f u).1 = (originalLit f v).1 ∧ (originalLit f u).2 ≠ (originalLit f v).2 := by
  rw [edges_image] at hit
  obtain ⟨⟨x,y⟩,edge,eq⟩ := List.mem_map.mp hit
  obtain ⟨l,m,atX,atY,pos,neg,base⟩ := edge_iff.mp edge
  cases eq
  rw [original_at atX,original_at atY]
  exact ⟨base,by simp [pos,neg]⟩

theorem source_adjacency {f : CNF Nat} {x y : Nat} (hx : x ∈ vertices (board f)) (hy : y ∈ vertices (board f)) :
    Adjacent (board f).2 x y ↔
      (originalLit f x).1 = (originalLit f y).1 ∧ (originalLit f x).2 ≠ (originalLit f y).2 := by
  constructor
  · rintro (forward | backward)
    · exact source_edges_forward forward
    · obtain ⟨same,sign⟩ := source_edges_forward backward
      exact ⟨same.symm,Ne.symm sign⟩
  · obtain ⟨p,l,rfl,px⟩ := live_iff.mp hx
    obtain ⟨q,m,rfl,qx⟩ := live_iff.mp hy
    rw [original_at px,original_at qx]
    rintro ⟨same,different⟩
    have arc {p q : Vertex} (e : (p,q) ∈ (ConflictTransversal.encode f).2) :
        (ticketName p,ticketName q) ∈ (board f).2 := by
      rw [edges_image]
      exact List.mem_map_of_mem e
    cases pos : l.2 <;> cases neg : m.2
    · exact (different (pos.trans neg.symm)).elim
    · exact .inr (arc (edge_iff.mpr ⟨m,l,qx,px,neg,pos,same.symm⟩))
    · exact .inl (arc (edge_iff.mpr ⟨l,m,px,qx,pos,neg,same⟩))
    · exact (different (pos.trans neg.symm)).elim

private theorem adjacency_live {f : CNF Nat} {x y : Nat} (h : Adjacent (board f).2 x y) :
    x ∈ vertices (board f) ∧ y ∈ vertices (board f) := by
  rcases h with forward | backward
  · exact vertices_of_edge forward
  · obtain ⟨hy,hx⟩ := vertices_of_edge backward
    exact ⟨hx,hy⟩

def HasOpposite (f : CNF Nat) (x : Nat) : Prop := ∃ y, Adjacent (board f).2 x y

theorem close_forward {f : CNF Nat} {x y : Nat} (live : x ∈ vertices (board f))
    (hy : y ∈ close (board f).2 x) :
    y ∈ vertices (board f) ∧ (originalLit f y).1 = (originalLit f x).1 := by
  let g := board f
  let ok v := v ∈ vertices g ∧ (originalLit f v).1 = (originalLit f x).1
  have expand {ls : List Nat} (safe : ∀ v ∈ ls, ok v) : ∀ v ∈ grow g.2 ls, ok v := by
    intro v found
    rcases mem_grow.mp found with there | ⟨u,used,edge⟩
    · exact safe _ there
    · have liveV := (adjacency_live edge).2
      exact ⟨liveV,((source_adjacency (safe u used).1 liveV).mp edge).1.symm.trans (safe u used).2⟩
  have start : ∀ v ∈ [x], ok v := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨live,rfl⟩
  exact expand (expand start) y hy

private theorem reaches {f : CNF Nat} {x y : Nat} (arc : Adjacent (board f).2 x y) :
    y ∈ grow (board f).2 [x] := mem_grow.mpr (.inr ⟨x,by simp,arc⟩)

theorem close_backward {f : CNF Nat} {x y : Nat}
    (hx : x ∈ vertices (board f)) (hy : y ∈ vertices (board f))
    (active : HasOpposite f x) (same : (originalLit f y).1 = (originalLit f x).1) :
    y ∈ close (board f).2 x := by
  apply mem_grow.mpr
  by_cases h : (originalLit f x).2 = (originalLit f y).2
  · obtain ⟨w,edge⟩ := active
    have liveW := (adjacency_live edge).2
    obtain ⟨key,other⟩ := (source_adjacency hx liveW).mp edge
    have next := (source_adjacency liveW hy).mpr
      ⟨key.symm.trans same.symm,fun eq => other (h.trans eq.symm)⟩
    exact .inr ⟨w,reaches edge,next⟩
  · exact .inl (reaches ((source_adjacency hx hy).mpr ⟨same.symm,h⟩))

private theorem close_self (f : CNF Nat) (x : Nat) : x ∈ close (board f).2 x :=
  mem_grow.mpr (.inl (mem_grow.mpr (.inl (by simp))))

private def nearby (f : CNF Nat) (x : Nat) : List Nat :=
  (board f).1.flatten.filter (fun y => (close (board f).2 x).contains y)

private theorem nearby_self {f : CNF Nat} {x : Nat} (hx : x ∈ vertices (board f)) :
    x ∈ nearby f x :=
  List.mem_filter.mpr ⟨all_vertices.mp hx,List.contains_iff_mem.mpr (close_self f x)⟩

theorem root_origin {f : CNF Nat} {x : Nat} (hx : x ∈ vertices (board f)) :
    rootOf (board f) x ∈ vertices (board f) ∧
      (originalLit f (rootOf (board f) x)).1 = (originalLit f x).1 := by
  have near : (nearby f x).headD x ∈ nearby f x := by
    cases h : nearby f x with
    | nil => exact (List.not_mem_nil (h ▸ nearby_self hx)).elim
    | cons y ys => exact List.mem_cons_self
  exact close_forward hx (List.contains_iff_mem.mp (List.mem_filter.mp near).2)

theorem roots_reflect {f : CNF Nat} {x y : Nat} (hx : x ∈ vertices (board f)) (hy : y ∈ vertices (board f))
    (eq : rootOf (board f) x = rootOf (board f) y) :
    (originalLit f x).1 = (originalLit f y).1 :=
  (root_origin hx).2.symm.trans
    ((congrArg (fun a => (originalLit f a).1) eq).trans (root_origin hy).2)

theorem roots_agree {f : CNF Nat} {x y : Nat}
    (hx : x ∈ vertices (board f)) (hy : y ∈ vertices (board f))
    (opX : HasOpposite f x) (opY : HasOpposite f y)
    (sameName : (originalLit f x).1 = (originalLit f y).1) :
    rootOf (board f) x = rootOf (board f) y := by
  have same : nearby f x = nearby f y := by
    apply List.filter_congr
    intro v live
    have hv := all_vertices.mpr live
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem]
    exact ⟨fun h => close_backward hy hv opY ((close_forward hx h).2.trans sameName),
      fun h => close_backward hx hv opX ((close_forward hy h).2.trans sameName.symm)⟩
  change (nearby f x).headD x = (nearby f y).headD y
  rw [same]
  cases h : nearby f y with
  | nil => exact (List.not_mem_nil (h ▸ nearby_self hy)).elim
  | cons v vs => rfl

theorem side_reads {f : CNF Nat} {x : Nat} (hx : x ∈ vertices (board f)) :
    sideOf (board f) x = ((originalLit f x).2 == (originalLit f (rootOf (board f) x)).2) := by
  have p := root_origin hx
  have adj : ConflictTransversal.Orientation.adjacent (board f).2 x (rootOf (board f) x) = true ↔
      (originalLit f x).2 ≠ (originalLit f (rootOf (board f) x)).2 := by
    rw [adjacent_exact,source_adjacency hx p.1]
    exact and_iff_right p.2.symm
  apply Bool.eq_iff_iff.mpr
  change (!ConflictTransversal.Orientation.adjacent (board f).2 x (rootOf (board f) x)) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq]
  exact (not_congr adj).trans not_ne_iff

private theorem relative (x y a : Bool) : (x == a) = (y == a) ↔ x = y := by
  cases x <;> cases y <;> cases a <;> decide

theorem image_pair_exact {f : CNF Nat} {x y : Nat}
    (hx : x ∈ vertices (board f)) (hy : y ∈ vertices (board f)) :
    Adjacent (board f).2 x y ↔ rootOf (board f) x = rootOf (board f) y ∧ sideOf (board f) x ≠ sideOf (board f) y := by
  constructor
  · intro edge
    have real := (source_adjacency hx hy).mp edge
    have reverse : Adjacent (board f).2 y x := edge.elim Or.inr Or.inl
    have roots := roots_agree hx hy ⟨y,edge⟩ ⟨x,reverse⟩ real.1
    refine ⟨roots,?_⟩
    rw [side_reads hx,side_reads hy,roots]
    exact fun same => real.2 ((relative ..).mp same)
  · rintro ⟨roots,different⟩
    rw [side_reads hx,side_reads hy,roots] at different
    exact (source_adjacency hx hy).mpr ⟨roots_reflect hx hy roots,fun same => different ((relative ..).mpr same)⟩

theorem none_blocked (f : CNF Nat) : (prepare (board f)).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c used
  obtain ⟨u,hu,_⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨inTags,found⟩ := List.mem_filter.mp hu
  obtain ⟨v,hv,conflicts⟩ := List.any_eq_true.mp found
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inTags
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  have compare : ConflictTransversal.Orientation.adjacent (board f).2 x y =
      ((rootOf (board f) x == rootOf (board f) y) && (sideOf (board f) x != sideOf (board f) y)) := by
    apply Bool.eq_iff_iff.mpr
    rw [adjacent_exact]
    simpa using (image_pair_exact hx hy)
  change (ConflictTransversal.Orientation.adjacent (board f).2 x y !=
    ((rootOf (board f) x == rootOf (board f) y) && (sideOf (board f) x != sideOf (board f) y))) = true at conflicts
  rw [compare] at conflicts
  simp at conflicts

#print axioms live_iff
#print axioms roots_agree
#print axioms image_pair_exact
#print axioms none_blocked

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image
