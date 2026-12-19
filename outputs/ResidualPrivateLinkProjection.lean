import ResidualPrivateLinkComponents
import ResidualSignedChoiceHallComponentScanNative
import ResidualPrivateLinkClauseWidth

namespace CanonicalResidual.PrivateLinkComponents.Projection

open Cslib.Logic.PL Cslib.Complexity Relation
open SignedChoice.FixedRows (occurrenceRows mem_occurrenceRows)
open SignedChoice.HallCuts.RowComponents
  (RowGraph Formed ClosedRows nodes options inside touch component component_closed component_subset mem_component
    mem_inside reachable_rows component_counts contained)

set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

abbrev Link := Nat × Nat × Nat
abbrev Input := CNF Nat × Nat

def endpoint (e : Link) (b : Bool) : Nat := if b then e.2.2 else e.2.1

def occurrences (f : CNF Nat) (v : Nat) (b : Bool) : List Nat :=
  occurrenceRows f (List.range f.length) (v,b)

def linkAt (f : CNF Nat) (v : Nat) : Option Link :=
  match occurrences f v false,occurrences f v true with
  | [i],[j] => if i != j then some (v,i,j) else none
  | _,_ => none

def links (f : CNF Nat) : List Link := f.distinctVars.filterMap (linkAt f)

def ends (e : Link) : List Nat := [e.2.1,e.2.2]

def graph (f : CNF Nat) : RowGraph := (f.length,(links f).map ends)

def region (p : Input) : List Nat :=
  let g := graph p.1
  nodes g (SignedChoice.CyclicSupport.reachRows (SignedChoice.HallCuts.RowComponents.graph g)) p.2

def localLinks (es : List Link) (ns : List Nat) : List Link :=
  es.filter fun e => contained ns (ends e)

def inRegion (f : CNF Nat) (ns : List Nat) : CNF Nat := ns.map (fun i => f.getD i [])

def outside (f : CNF Nat) (ns : List Nat) : CNF Nat :=
  ((List.range f.length).filter fun i => !(ns.contains i)).map (fun i => f.getD i [])

def border (f : CNF Nat) (ns names : List Nat) : Clause Nat :=
  ((inRegion f ns).flatten.filter fun l => !(names.contains l.1)).dedup

def summary (f : CNF Nat) (ns : List Nat) (es : List Link) : CNF Nat :=
  if ns.length ≤ es.length then [] else [border f ns (es.map Prod.fst)]

def reduceAt (p : Input) : CNF Nat :=
  if p.2 < p.1.length then
    let ns := region p
    let es := localLinks (links p.1) ns
    outside p.1 ns ++ summary p.1 ns es
  else p.1

/-- Start at the first clause incident to a recognized link. -/
def reduce (f : CNF Nat) : CNF Nat :=
  (links f).head?.elim f (fun e => reduceAt (f,e.2.1))

private theorem linkAt_fields {f : CNF Nat} {v : Nat} {e : Link} (hit : linkAt f v = some e) :
    e.1 = v ∧ e.2.1 ≠ e.2.2 ∧ ∀ b, occurrences f e.1 b = [endpoint e b] := by
  unfold linkAt at hit
  split at hit
  · rename_i i j neg pos
    split at hit
    · rename_i ne
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨rfl,bne_iff_ne.mp ne,fun b => by cases b <;> assumption⟩
    · contradiction
  · contradiction

theorem link_fields {f : CNF Nat} {e : Link} (used : e ∈ links f) :
    e.2.1 ≠ e.2.2 ∧ ∀ b, endpoint e b < f.length ∧
      ∀ i < f.length, (e.1,b) ∈ f.getD i [] ↔ endpoint e b = i := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp used
  obtain ⟨_,apart,fields⟩ := linkAt_fields hit
  refine ⟨apart,fun b => ?_⟩
  have exists_ := mem_occurrenceRows.mp (show endpoint e b ∈ occurrences f e.1 b by simp [fields b])
  refine ⟨List.mem_range.mp exists_.1,fun i hi => ?_⟩
  constructor
  · intro here
    have inList : i ∈ occurrences f e.1 b := mem_occurrenceRows.mpr ⟨List.mem_range.mpr hi,here⟩
    rw [fields b,List.mem_singleton] at inList
    exact inList.symm
  · intro eq
    exact eq ▸ exists_.2

theorem link_names_nodup (f : CNF Nat) : ((links f).map Prod.fst).Nodup := by
  have built (vs : List Nat) : ((vs.filterMap (linkAt f)).map Prod.fst).Sublist vs := by
    induction vs with
    | nil => exact .slnil
    | cons v vs ih =>
      cases hit : linkAt f v with
      | none =>
        simpa only [List.filterMap_cons_none hit] using ih.cons v
      | some e =>
        simpa only [List.filterMap_cons_some hit,List.map_cons,(linkAt_fields hit).1] using ih.cons_cons v
  exact (CNF.nodup_distinctVars f).sublist (built _)

theorem graph_formed (f : CNF Nat) : Formed (graph f) := by
  intro edge used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  have fields := link_fields he
  refine ⟨rfl,by simp [ends,fields.1],fun v hv => ?_⟩
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact (fields.2 false).1
  · exact (fields.2 true).1

private abbrev rIndex (f : CNF Nat) := Fin (graph f).1
private abbrev eIndex (f : CNF Nat) := Fin (graph f).2.length

private def edgeAt (f : CNF Nat) (j : eIndex f) : Link :=
  (links f)[j.val]'(by simpa only [graph,List.length_map] using j.isLt)

private theorem edgeAt_used (f : CNF Nat) (j : eIndex f) : edgeAt f j ∈ links f :=
  List.getElem_mem _

private theorem edgeAt_bound (f : CNF Nat) (j : eIndex f) (b : Bool) :
    endpoint (edgeAt f j) b < (graph f).1 :=
  ((link_fields (edgeAt_used f j)).2 b).1

private theorem edgeAt_names (f : CNF Nat) :
    Function.Injective (fun j : eIndex f => (edgeAt f j).1) := by
  intro i j same
  have hi : i.val < ((links f).map Prod.fst).length := by simpa only [graph,List.length_map] using i.isLt
  have hj : j.val < ((links f).map Prod.fst).length := by simpa only [graph,List.length_map] using j.isLt
  exact Fin.ext (((link_names_nodup f).getElem_inj_iff (hi := hi) (hj := hj)).mp
    (by simpa only [List.getElem_map,edgeAt] using same))

private theorem mem_options {f : CNF Nat} {j : eIndex f} {i : rIndex f} :
    i ∈ options (graph f) j ↔ ∃ b, endpoint (edgeAt f j) b = i.val := by
  simp only [options,Finset.mem_filter,Finset.mem_univ,true_and,Bool.exists_bool]
  change i.val ∈ ((links f).map ends)[j.val] ↔ _
  simp [List.getElem_map,ends,edgeAt,endpoint,eq_comm]

private noncomputable abbrev area (f : CNF Nat) (root : rIndex f) := component (options (graph f)) root
private noncomputable abbrev localEdges (f : CNF Nat) (root : rIndex f) := inside (options (graph f)) (area f root)
private abbrev AreaRow (f : CNF Nat) (root : rIndex f) := {i : rIndex f // i ∈ area f root}
private abbrev AreaLink (f : CNF Nat) (root : rIndex f) := {j : eIndex f // j ∈ localEdges f root}

private def areaName (f : CNF Nat) (root : rIndex f) : AreaLink f root ↪ Nat :=
  ⟨fun e => (edgeAt f e.val).1,fun _ _ h => Subtype.ext (edgeAt_names f h)⟩

private def areaEnd (f : CNF Nat) (root : rIndex f) : Ends (AreaRow f root) (AreaLink f root) :=
  fun e b =>
    let i : rIndex f := ⟨endpoint (edgeAt f e.val) b,edgeAt_bound f e.val b⟩
    ⟨i,(mem_inside.mp e.property) (mem_options.mpr ⟨b,rfl⟩)⟩

private def areaRows (f : CNF Nat) (root : rIndex f) (i : AreaRow f root) : Clause Nat :=
  f.getD i.val.val []

private theorem area_fits (f : CNF Nat) (root : rIndex f) :
    Fits (areaEnd f root) (areaName f root) (areaRows f root) := by
  intro i e b
  change ((edgeAt f e.val).1,b) ∈ f.getD i.val.val [] ↔ _
  rw [((link_fields (edgeAt_used f e.val)).2 b).2 _ i.val.isLt]
  constructor
  · exact fun same => Subtype.ext (Fin.ext same)
  · exact fun same => congrArg (fun w : AreaRow f root => w.val.val) same

private theorem reach_symm {A B : Type} {opts : A → Finset B} {u v : B}
    (path : ReflTransGen (touch opts) u v) : ReflTransGen (touch opts) v u := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨i,first,last⟩ := edge
    exact (ReflTransGen.single ⟨i,last,first⟩).trans ih

private theorem area_connected (f : CNF Nat) (root : rIndex f) : Connected (areaEnd f root) := by
  classical
  intro s nonempty proper
  by_contra! noCut
  let forget : AreaRow f root ↪ rIndex f := Function.Embedding.subtype _
  let mapped := s.map forget
  have closed : ClosedRows (options (graph f)) mapped := by
    rintro e ⟨i,opts,seen⟩ j joins
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp seen
    have insideE : e ∈ localEdges f root := mem_inside.mpr (component_closed _ _ e ⟨v.val,opts,v.property⟩)
    let edge : AreaLink f root := ⟨e,insideE⟩
    obtain ⟨b,left⟩ := mem_options.mp opts
    obtain ⟨c,right⟩ := mem_options.mp joins
    have eqLeft : areaEnd f root edge b = v := Subtype.ext (Fin.ext left)
    by_cases same : c = b
    · subst c
      have eq : v.val = j := Fin.ext (left.symm.trans right)
      exact Finset.mem_map.mpr ⟨v,hv,eq⟩
    · have other : c = !b := by cases b <;> cases c <;> simp_all
      have inside : areaEnd f root edge (!b) ∈ s := noCut edge b (eqLeft.symm ▸ hv)
      exact Finset.mem_map.mpr ⟨_,inside,Fin.ext (other ▸ right)⟩
  obtain ⟨v,used⟩ := nonempty
  have mem : v.val ∈ mapped := Finset.mem_map.mpr ⟨v,used,rfl⟩
  have sub := component_subset closed mem
  apply proper
  apply Finset.univ_subset_iff.mp
  intro w _
  have left := reach_symm (mem_component.mp v.property)
  have right := mem_component.mp w.property
  have found := sub (mem_component.mpr (left.trans right))
  obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp found
  exact (Subtype.ext eq : u = w) ▸ hu

private theorem mem_region {f : CNF Nat} {root i : rIndex f} :
    i.val ∈ region (f,root.val) ↔ i ∈ area f root :=
  reachable_rows (graph_formed f) root i

theorem region_bounded {f : CNF Nat} {r i : Nat} (used : i ∈ region (f,r)) : i < f.length :=
  List.mem_range.mp (List.mem_filter.mp used).1

theorem region_contains_ends {f : CNF Nat} {e : Link} (used : e ∈ links f) :
    e.2.1 ∈ region (f,e.2.1) ∧ e.2.2 ∈ region (f,e.2.1) := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp used
  let j : eIndex f := ⟨i,by simpa only [graph,List.length_map] using hi⟩
  have fields := link_fields used
  let left : rIndex f := ⟨e.2.1,(fields.2 false).1⟩
  let right : rIndex f := ⟨e.2.2,(fields.2 true).1⟩
  have eql : endpoint (edgeAt f j) false = left.val := by
    change endpoint (links f)[i] false = left.val
    rw [eq]
    rfl
  have eqr : endpoint (edgeAt f j) true = right.val := by
    change endpoint (links f)[i] true = right.val
    rw [eq]
    rfl
  exact ⟨(mem_region (root := left) (i := left)).mpr (mem_component.mpr .refl),
    (mem_region (root := left) (i := right)).mpr (mem_component.mpr
      (ReflTransGen.single ⟨j,mem_options.mpr ⟨false,eql⟩,mem_options.mpr ⟨true,eqr⟩⟩))⟩

theorem region_single_link {f : CNF Nat} {e : Link} (only : links f = [e]) :
    region (f,e.2.1) = (List.range f.length).filter (fun i => i == e.2.1 || i == e.2.2) := by
  have used : e ∈ links f := only.symm ▸ List.mem_singleton_self e
  let root : rIndex f := ⟨e.2.1,((link_fields used).2 false).1⟩
  let dest : rIndex f := ⟨e.2.2,((link_fields used).2 true).1⟩
  let endsSet : Finset (rIndex f) := {root,dest}
  have closed : ClosedRows (options (graph f)) endsSet := by
    intro a _ i opts
    have actual : edgeAt f a = e := List.mem_singleton.mp (only ▸ edgeAt_used f a)
    obtain ⟨b,eq⟩ := mem_options.mp opts
    rw [actual] at eq
    cases b
    · have same : i = root := Fin.ext eq.symm
      simp [endsSet,same]
    · have same : i = dest := Fin.ext eq.symm
      simp [endsSet,same]
  have confined := component_subset closed (show root ∈ endsSet by simp [endsSet])
  have both := region_contains_ends used
  unfold region SignedChoice.HallCuts.RowComponents.nodes
  apply List.filter_congr
  intro i hi
  have bound : i < f.length := List.mem_range.mp hi
  let a : rIndex f := ⟨i,bound⟩
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true_iff,beq_iff_eq,beq_iff_eq]
  constructor
  · intro on
    have here : i ∈ region (f,e.2.1) := List.mem_filter.mpr ⟨hi,on⟩
    have inArea : a ∈ area f root := mem_region.mp here
    have atEnds := confined inArea
    simp only [endsSet,Finset.mem_insert,Finset.mem_singleton] at atEnds
    exact atEnds.imp (fun eq => congrArg Fin.val eq) (fun eq => congrArg Fin.val eq)
  · rintro (rfl | rfl)
    · exact (List.mem_filter.mp both.1).2
    · exact (List.mem_filter.mp both.2).2

private theorem local_link_iff {f : CNF Nat} {root : rIndex f} {e : eIndex f} :
    edgeAt f e ∈ localLinks (links f) (region (f,root.val)) ↔ e ∈ localEdges f root := by
  rw [localLinks,List.mem_filter,mem_inside,and_iff_right (edgeAt_used f e)]
  constructor
  · intro both i hi
    obtain ⟨b,hb⟩ := mem_options.mp hi
    have hit := List.all_eq_true.mp both (endpoint (edgeAt f e) b) (by cases b <;> simp [ends,endpoint])
    exact mem_region.mp (hb ▸ List.contains_iff_mem.mp hit)
  · intro within
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨b,eq⟩ : ∃ b, endpoint (edgeAt f e) b = v := by
      simpa [ends,endpoint,Bool.exists_bool,eq_comm] using hv
    let i : rIndex f := ⟨endpoint (edgeAt f e) b,edgeAt_bound f e b⟩
    exact List.contains_iff_mem.mpr (eq ▸ (mem_region (i := i)).mpr (within (mem_options.mpr ⟨b,rfl⟩)))

private theorem local_name_exact {f : CNF Nat} {root : rIndex f} {v : Nat} :
    v ∈ Set.range (areaName f root) ↔
      v ∈ (localLinks (links f) (region (f,root.val))).map Prod.fst := by
  constructor
  · rintro ⟨e,rfl⟩
    exact List.mem_map_of_mem (local_link_iff.mpr e.property)
  · intro listed
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp listed
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he).1
    let j : eIndex f := ⟨i,by simpa only [graph,List.length_map] using hi⟩
    have eq : edgeAt f j = e := value
    exact ⟨⟨j,local_link_iff.mp (eq.symm ▸ he)⟩,congrArg Prod.fst eq⟩

private theorem region_counts (f : CNF Nat) (root : rIndex f) :
    Fintype.card (AreaRow f root) = (region (f,root.val)).length ∧
    Fintype.card (AreaLink f root) = (localLinks (links f) (region (f,root.val))).length := by
  rw [Fintype.card_coe,Fintype.card_coe]
  obtain ⟨rows,es⟩ := component_counts (graph_formed f) root
  refine ⟨rows,es.trans ?_⟩
  change ((links f).map ends |>.filter (contained (region (f,root.val)))).length = _
  rw [List.filter_map,List.length_map]
  rfl

theorem region_edge_floor (f : CNF Nat) (root : Fin f.length) :
    (region (f,root.val)).length ≤
      (localLinks (links f) (region (f,root.val))).length + 1 := by
  obtain ⟨rows,es⟩ := region_counts f root
  rw [← rows,← es]
  exact connected_edge_floor (area_connected f root)

private theorem border_exact (f : CNF Nat) (root : rIndex f) (a : Nat → Bool) :
    (border f (region (f,root.val)) ((localLinks (links f) (region (f,root.val))).map Prod.fst)).eval a = true ↔
      ∃ v : AreaRow f root, (exterior (areaName f root) (areaRows f root v)).eval a = true := by
  simp only [border,inRegion,Clause.eval_eq_true_iff,List.mem_dedup,List.mem_filter,List.mem_flatten,
    List.mem_map,mem_exterior,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨l,⟨⟨r,⟨i,hi,rfl⟩,seen⟩,outside⟩,on⟩
    let j : rIndex f := ⟨i,region_bounded hi⟩
    exact ⟨⟨j,mem_region.mp hi⟩,l,⟨seen,fun used => outside (List.contains_iff_mem.mpr (local_name_exact.mp used))⟩,on⟩
  · rintro ⟨v,l,⟨seen,outside⟩,on⟩
    exact ⟨l,⟨⟨_,⟨v.val.val,mem_region.mpr v.property,rfl⟩,seen⟩,
      fun h => outside (local_name_exact.mpr (List.contains_iff_mem.mp h))⟩,on⟩

theorem summary_exact (f : CNF Nat) (root : rIndex f) (a : Nat → Bool) :
    (summary f (region (f,root.val)) (localLinks (links f) (region (f,root.val)))).eval a = true ↔
      Projects (areaName f root) (areaRows f root) a := by
  obtain ⟨rows,es⟩ := region_counts f root
  rw [connected_boundary_exact (area_connected f root) (area_fits f root),rows,es,summary]
  by_cases enough : (region (f,root.val)).length ≤ (localLinks (links f) (region (f,root.val))).length
  · simp [enough,CNF.eval_nil]
  · simpa [enough,CNF.eval_cons,CNF.eval_nil] using border_exact f root a

private theorem region_border_names (f : CNF Nat) (root : rIndex f) :
    WidthBarrier.boundary (areaName f root) (areaRows f root) =
      DistinctSupports.support
        (border f (region (f,root.val)) ((localLinks (links f) (region (f,root.val))).map Prod.fst)) := by
  classical
  ext n
  simp only [WidthBarrier.boundary,Finset.mem_biUnion,Finset.mem_univ,true_and,WidthBarrier.fringe_iff,
    DistinctSupports.support_mem,border,inRegion,List.mem_dedup,List.mem_filter,List.mem_flatten,
    List.mem_map,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨v,⟨l,used,eq⟩,off⟩
    exact ⟨l,⟨⟨_,⟨v.val.val,mem_region.mpr v.property,rfl⟩,used⟩,
      fun hit => off (eq ▸ local_name_exact.mpr (List.contains_iff_mem.mp hit))⟩,eq⟩
  · rintro ⟨l,⟨⟨_,⟨i,hi,rfl⟩,used⟩,off⟩,eq⟩
    let j : rIndex f := ⟨i,region_bounded hi⟩
    exact ⟨⟨j,mem_region.mp hi⟩,⟨l,used,eq⟩,fun hit =>
      off (List.contains_iff_mem.mpr (local_name_exact.mp (eq.symm ▸ hit)))⟩

theorem deficient_region_border_width {f : CNF Nat} (root : Fin f.length)
    (linear : HornPair.LinearThree f)
    (triangleFree : CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.NoTriangle f)
    (many : 2 ≤ (region (f,root.val)).length)
    (deficient : (localLinks (links f) (region (f,root.val))).length < (region (f,root.val)).length) :
    4 ≤ (DistinctSupports.support
      (border f (region (f,root.val)) ((localLinks (links f) (region (f,root.val))).map Prod.fst))).card := by
  classical
  let q : rIndex f := root
  have cfg : WidthBarrier.Model f (areaEnd f q) (areaName f q) (areaRows f q) := by
    refine ⟨linear,triangleFree,?_,area_fits f q,area_connected f q,?_⟩
    · intro v
      change f.getD v.val.val [] ∈ f
      rw [List.getD_eq_getElem _ _ v.val.isLt]
      exact List.getElem_mem _
    · intro e eq
      have equal := congrArg (fun v : AreaRow f q => v.val.val) eq
      exact (link_fields (edgeAt_used f e.val)).1 equal
  obtain ⟨numRows,numLinks⟩ := region_counts f q
  have result := WidthBarrier.deficient_boundary cfg (numRows.symm ▸ many)
    (numRows.symm ▸ numLinks.symm ▸ deficient)
  rwa [region_border_names] at result

theorem deficient_region_cnf_width {f : CNF Nat} (root : Fin f.length)
    (linear : HornPair.LinearThree f)
    (triangleFree : CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.NoTriangle f)
    (many : 2 ≤ (region (f,root.val)).length)
    (deficient : (localLinks (links f) (region (f,root.val))).length < (region (f,root.val)).length)
    (plain : SignedPropagationSubstitution.tautology
      (border f (region (f,root.val)) ((localLinks (links f) (region (f,root.val))).map Prod.fst)) = false)
    {g : CNF Nat}
    (same : ∀ a : Nat → Bool, g.eval a = true ↔
      (summary f (region (f,root.val)) (localLinks (links f) (region (f,root.val)))).eval a = true) :
    ∃ c ∈ g, 4 ≤ c.length := by
  have law (a : Nat → Bool) := same a
  simp only [summary,ite_eq_right (not_le_of_gt deficient),CNF.eval_cons,CNF.eval_nil,Bool.and_true] at law
  obtain ⟨c,used,low⟩ := WidthBarrier.non_taut_width_lower plain law
  exact ⟨c,used,(deficient_region_border_width root linear triangleFree many deficient).trans low⟩

#print axioms deficient_region_border_width
#print axioms deficient_region_cnf_width

private theorem exterior_untouched {f : CNF Nat} {root i : rIndex f} (off : i ∉ area f root)
    {l : Literal Nat} (used : l ∈ f.getD i.val []) : l.1 ∉ Set.range (areaName f root) := by
  rintro ⟨e,h⟩
  have sameLit : (areaName f root e,l.2) = l := Prod.ext h rfl
  have hit : ((edgeAt f e.val).1,l.2) ∈ f.getD i.val [] := sameLit.symm ▸ used
  have same := (((link_fields (edgeAt_used f e.val)).2 l.2).2 _ i.isLt).mp hit
  exact off ((mem_inside.mp e.property) (mem_options.mpr ⟨l.2,same⟩))

private theorem outside_eval {f : CNF Nat} {root : rIndex f} {a b : Nat → Bool}
    (agrees : ∀ v, v ∉ Set.range (areaName f root) → b v = a v) :
    (outside f (region (f,root.val))).eval b = (outside f (region (f,root.val))).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  apply forall_congr'
  intro row
  apply forall_congr'
  intro used
  obtain ⟨i,inFilter,rfl⟩ := List.mem_map.mp used
  obtain ⟨bounded,away⟩ := List.mem_filter.mp inFilter
  let id : rIndex f := ⟨i,List.mem_range.mp bounded⟩
  have no : id ∉ area f root := fun near => by
    have yes : (region (f,root.val)).contains i = true :=
      List.contains_iff_mem.mpr (mem_region.mpr near)
    simp only [yes,Bool.not_true,Bool.false_eq_true] at away
  have equal : (f.getD i []).eval b = (f.getD i []).eval a :=
    Clause.eval_congr (fun l hl => agrees l.1 (exterior_untouched no hl))
  rw [equal]

theorem outside_eval_names {f : CNF Nat} (root : Fin f.length) {a b : Nat → Bool}
    (agrees : ∀ v, v ∉ (localLinks (links f) (region (f,root.val))).map Prod.fst → b v = a v) :
    (outside f (region (f,root.val))).eval b = (outside f (region (f,root.val))).eval a :=
  outside_eval (root := root) (fun v off => agrees v (fun used => off (local_name_exact.mpr used)))

theorem reduceAt_exact {f : CNF Nat} (root : rIndex f) (a : Nat → Bool) :
    (reduceAt (f,root.val)).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, v ∉ Set.range (areaName f root) → b v = a v := by
  have split (b : Nat → Bool) : f.eval b = true ↔
      (outside f (region (f,root.val))).eval b = true ∧ ∀ v, (areaRows f root v).eval b = true := by
    constructor
    · intro model
      have all := (CNF.eval_eq_true_iff ..).mp model
      refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun v => ?_⟩
      · intro row used
        obtain ⟨i,inFilter,rfl⟩ := List.mem_map.mp used
        have hi := List.mem_range.mp (List.mem_filter.mp inFilter).1
        exact all _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      · simpa only [areaRows,List.getD_eq_getElem _ _ v.val.isLt] using all _ (List.getElem_mem v.val.isLt)
    · rintro ⟨rest,within⟩
      apply (CNF.eval_eq_true_iff ..).mpr
      intro row used
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
      let j : rIndex f := ⟨i,hi⟩
      by_cases here : j ∈ area f root
      · have yes := within ⟨j,here⟩
        change (f.getD i []).eval b = true at yes
        rwa [List.getD_eq_getElem _ _ hi] at yes
      · have absent : !(region (f,root.val)).contains i = true := by
          have no : i ∉ region (f,root.val) := fun found => here (mem_region.mp found)
          simpa [Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem] using no
        exact (CNF.eval_eq_true_iff ..).mp rest _ (List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,absent⟩,List.getD_eq_getElem _ _ hi⟩)
  have validRoot : root.val < f.length := root.isLt
  have route : reduceAt (f,root.val) =
      outside f (region (f,root.val)) ++
        summary f (region (f,root.val)) (localLinks (links f) (region (f,root.val))) := by
    simp [reduceAt,validRoot]
  rw [route,CNF.eval_append,Bool.and_eq_true,summary_exact f root a]
  constructor
  · rintro ⟨rest,b,within,agrees⟩
    exact ⟨b,(split b).mpr ⟨(outside_eval agrees).trans rest,within⟩,agrees⟩
  · rintro ⟨b,model,agrees⟩
    obtain ⟨rest,within⟩ := (split b).mp model
    exact ⟨(outside_eval agrees).symm.trans rest,b,within,agrees⟩

theorem reduceAt_exact_names {f : CNF Nat} (root : Fin f.length) (a : Nat → Bool) :
    (reduceAt (f,root.val)).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧
        ∀ v, v ∉ (localLinks (links f) (region (f,root.val))).map Prod.fst → b v = a v := by
  rw [reduceAt_exact root a]
  constructor
  · rintro ⟨b,good,kept⟩
    exact ⟨b,good,fun v off => kept v (fun used => off (local_name_exact.mp used))⟩
  · rintro ⟨b,good,kept⟩
    exact ⟨b,good,fun v off => kept v (fun used => off (local_name_exact.mpr used))⟩

theorem reduceAt_sat (p : Input) : (reduceAt p).Satisfiable ↔ p.1.Satisfiable := by
  rcases p with ⟨f,r⟩
  by_cases h : r < f.length
  · let root : rIndex f := ⟨r,h⟩
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,yes,_⟩ := (reduceAt_exact root a).mp model
      exact ⟨b,yes⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(reduceAt_exact root a).mpr ⟨a,model,fun _ _ => rfl⟩⟩
  · simp [reduceAt,h]

theorem reduceAt_extends {f : CNF Nat} (root : Fin f.length) (a : Nat → Bool) :
    (reduceAt (f,root.val)).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ (reduceAt (f,root.val)).vars,b v = a v := by
  have validRoot : root.val < f.length := root.isLt
  let ns := region (f,root.val)
  let es := localLinks (links f) ns
  have form : reduceAt (f,root.val) = outside f ns ++ summary f ns es := by
    simp [reduceAt,validRoot,ns,es]
  constructor
  · intro model
    obtain ⟨b,yes,agrees⟩ := (reduceAt_exact root a).mp model
    refine ⟨b,yes,?_⟩
    intro v active
    apply agrees
    obtain ⟨r,used,s,lit⟩ := CNF.mem_vars.mp active
    rw [form] at used
    rcases List.mem_append.mp used with old | new
    · obtain ⟨i,inFilter,rfl⟩ := List.mem_map.mp old
      obtain ⟨below,away⟩ := List.mem_filter.mp inFilter
      let j : rIndex f := ⟨i,List.mem_range.mp below⟩
      have absent : j ∉ area f root := fun near => by
        have yes : ns.contains i = true := List.contains_iff_mem.mpr (mem_region.mpr near)
        simp only [yes,Bool.not_true,Bool.false_eq_true] at away
      exact exterior_untouched absent lit
    · unfold summary at new
      split at new
      · exact (List.not_mem_nil new).elim
      · obtain rfl := List.mem_singleton.mp new
        have absent := (List.mem_filter.mp (List.mem_dedup.mp lit)).2
        intro h
        have occurs : (es.map Prod.fst).contains v = true := List.contains_iff_mem.mpr (local_name_exact.mp h)
        simp only [occurs,Bool.not_true,Bool.false_eq_true] at absent
  · rintro ⟨b,model,agrees⟩
    have output := (reduceAt_exact root b).mpr ⟨b,model,fun _ _ => rfl⟩
    exact (CNF.eval_congr agrees).symm.trans output

theorem reduce_extends (f : CNF Nat) (a : Nat → Bool) :
    (reduce f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (reduce f).vars,b v = a v := by
  cases hit : (links f).head? with
  | none =>
    simp only [reduce,hit,Option.elim_none]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,
      fun ⟨b,yes,same⟩ => (CNF.eval_congr same).symm.trans yes⟩
  | some e =>
    have used := List.mem_of_mem_head? hit
    have bound := ((link_fields used).2 false).1
    simpa only [reduce,hit,Option.elim_some] using reduceAt_extends (f := f) ⟨e.2.1,bound⟩ a

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  cases found : (links f).head? with
  | none => simp [reduce,found]
  | some link => simpa only [reduce,found,Option.elim_some] using reduceAt_sat (f,link.2.1)

def prepare (f : CNF Nat) : CNF Nat := reduce (CompanionCollapse.collapse f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (reduce_sat _).trans (CompanionCollapse.collapse_sat f)

def run (f : CNF Nat) : Option Bool :=
  let g := prepare f
  if OrientedLinkBatch.Reduction.binary g then some (TwoSAT.solve g) else OrientedLinkBatch.Matching.run f

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  change (if OrientedLinkBatch.Reduction.binary (prepare f) then some (TwoSAT.solve (prepare f))
    else OrientedLinkBatch.Matching.run f) = some b at hit
  split at hit
  · rename_i yes
    obtain rfl := (Option.some.inj hit).symm
    have thin : ∀ r ∈ prepare f,r.length ≤ 2 := fun r used =>
      of_decide_eq_true (List.all_eq_true.mp yes r used)
    exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right thin)).trans (prepare_sat f)
  · exact OrientedLinkBatch.Matching.run_exact hit

end CanonicalResidual.PrivateLinkComponents.Projection
