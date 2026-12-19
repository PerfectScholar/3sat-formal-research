import ResidualColourPaletteBoundaryEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open PalettePaths (AdjacencyImage Listed Trio slots)
open CrownSideRepair (boundary mem_boundary)

def moved (p : Input) (h : Graph) (f : Nat → Nat) : Input :=
  (h,(f p.2.1,f p.2.2.1,f p.2.2.2))

private theorem slot_image (p : Input) (h : Graph) (f : Nat → Nat) :
    slots (moved p h f).2 = (slots p.2).map f := rfl

private theorem fixed_slot_live {p : Input} (tri : Triangle p) :
    p.2.1 ∈ p.1.1 ∧ p.2.2.1 ∈ p.1.1 ∧ base p ∈ p.1.1 :=
  ⟨tri.listed List.mem_cons_self,tri.listed (List.mem_cons_of_mem _ List.mem_cons_self),
    tri.listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem triangle_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) : Triangle (moved p h f) := by
  obtain ⟨a,b,c⟩ := fixed_slot_live tri
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy
    rw [slot_image] at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact img.names.lower (tri.listed hx)
  · rw [slot_image]
    exact tri.distinct.map img.injective
  · exact (img.edges _ a _ b).trans tri.firstSecond
  · exact (img.edges _ a _ c).trans tri.firstBase
  · exact (img.edges _ b _ c).trans tri.secondBase

private theorem fence_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {x : Nat} (hx : x ∈ p.1.1) :
    fence (moved p h f) (f x) = fence p x := by
  unfold fence
  rw [slot_image]
  have contains : ((slots p.2).map f).contains (f x) = (slots p.2).contains x := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_map]
    exact ⟨fun ⟨y,hy,eq⟩ => (img.injective eq) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  change (((slots p.2).map f).contains (f x) || adjacent h (f (base p)) (f x)) = _
  rw [contains,img.edges _ (fixed_slot_live tri).2.2 _ hx]

theorem outer_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) :
    Listed f (outer p) (outer (moved p h f)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨live,flag⟩ := mem_outer.mp hy
    obtain ⟨x,hx,rfl⟩ := (img.names y).mp live
    exact ⟨x,mem_outer.mpr ⟨hx,(fence_image img tri hx).symm.trans flag⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨live,flag⟩ := mem_outer.mp hx
    exact mem_outer.mpr ⟨img.names.lower live,(fence_image img tri live).trans flag⟩

theorem inner_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) :
    Listed f (inner p) (inner (moved p h f)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨live,flag⟩ := mem_inner.mp hy
    obtain ⟨x,hx,rfl⟩ := (img.names y).mp live
    exact ⟨x,mem_inner.mpr ⟨hx,(fence_image img tri hx).symm.trans flag⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨live,flag⟩ := mem_inner.mp hx
    exact mem_inner.mpr ⟨img.names.lower live,(fence_image img tri live).trans flag⟩

private theorem hidden_arc_live {p : Input} {x y : Nat} (a : Merge.Arc (hidden p).2 x y) :
    x ∈ inner p ∧ y ∈ inner p :=
  a.elim (fun e => OnePortPeel.induced_scope _ _ _ e) (fun e => (OnePortPeel.induced_scope _ _ _ e).symm)

private theorem hidden_arc_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {x y : Nat}
    (hx : x ∈ inner p) (hy : y ∈ inner p) :
    Merge.Arc (hidden (moved p h f)).2 (f x) (f y) ↔ Merge.Arc (hidden p).2 x y := by
  have left := (inner_image img tri).lower hx
  have right := (inner_image img tri).lower hy
  change ((f x,f y) ∈ (hidden (moved p h f)).2 ∨ (f y,f x) ∈ (hidden (moved p h f)).2) ↔
    ((x,y) ∈ (hidden p).2 ∨ (y,x) ∈ (hidden p).2)
  rw [← adjacent_iff,← adjacent_iff]
  have same : adjacent (hidden (moved p h f)) (f x) (f y) = adjacent (hidden p) x y :=
    (induced_adjacent left right).trans ((img.edges _ (mem_inner.mp hx).1 _ (mem_inner.mp hy).1).trans
      (induced_adjacent hx hy).symm)
  rw [same]

private theorem hidden_walk_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) (x y : Nat) :
    Merge.Walk (hidden (moved p h f)).2 (f x) (f y) ↔ Merge.Walk (hidden p).2 x y := by
  classical
  have invert : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun img.injective
  have liftForward (a b : Nat) (linked : Merge.Arc (hidden p).2 a b) :
      Merge.Arc (hidden (moved p h f)).2 (f a) (f b) := by
    obtain ⟨ha,hb⟩ := hidden_arc_live linked
    exact (hidden_arc_image img tri ha hb).mpr linked
  have liftBack (a b : Nat) (linked : Merge.Arc (hidden (moved p h f)).2 a b) :
      Merge.Arc (hidden p).2 (Function.invFun f a) (Function.invFun f b) := by
    obtain ⟨ha,hb⟩ := hidden_arc_live linked
    obtain ⟨u,hu,rfl⟩ := (inner_image img tri a).mp ha
    obtain ⟨v,hv,rfl⟩ := (inner_image img tri b).mp hb
    rw [invert u,invert v]
    exact (hidden_arc_image img tri hu hv).mp linked
  constructor
  · intro path
    have lifted : Merge.Walk (hidden p).2 (Function.invFun f (f x)) (Function.invFun f (f y)) :=
      Relation.ReflTransGen.lift (Function.invFun f) liftBack _ _ path
    rwa [invert x,invert y] at lifted
  · exact Relation.ReflTransGen.lift f liftForward _ _

theorem piece_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) (x : Nat) :
    Listed f (piece p x) (piece (moved p h f) (f x)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨live,path⟩ := piece_member.mp hy
    obtain ⟨z,hz,rfl⟩ := (inner_image img tri y).mp live
    exact ⟨z,piece_member.mpr ⟨hz,(hidden_walk_image img tri x z).mp path⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨live,path⟩ := piece_member.mp hz
    exact piece_member.mpr ⟨(inner_image img tri).lower live,(hidden_walk_image img tri x z).mpr path⟩

theorem boundary_image {g h : Graph} {f : Nat → Nat} (img : AdjacencyImage g h f)
    {r s : List Nat} (names : Listed f r s) (scope : r ⊆ g.1) :
    Listed f (boundary g r) (boundary h s) := by
  intro y
  constructor
  · intro hy
    obtain ⟨live,out,u,hu,edge⟩ := mem_boundary.mp hy
    obtain ⟨z,hz,rfl⟩ := (img.names y).mp live
    obtain ⟨v,hv,rfl⟩ := (names u).mp hu
    exact ⟨z,mem_boundary.mpr ⟨hz,fun hit => out (names.lower hit),v,hv,
      (img.edges z hz v (scope hv)).symm.trans edge⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨live,out,v,hv,edge⟩ := mem_boundary.mp hz
    exact mem_boundary.mpr ⟨img.names.lower live,
      fun hit => out ((names.at_image img.injective _).mp hit),f v,names.lower hv,
      (img.edges z live v (scope hv)).trans edge⟩

theorem pin_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {x : Nat} (hx : x ∈ p.1.1) :
    pinned (moved p h f) (f x) = pinned p x := by
  obtain ⟨a,b,_⟩ := fixed_slot_live tri
  have same (u v : Nat) : f u = f v ↔ u = v := ⟨fun eq => img.injective eq,congrArg f⟩
  have edgeA := img.edges x hx _ a
  have edgeB := img.edges x hx _ b
  simp only [pinned,moved,base,beq_iff_eq,same,edgeA,edgeB]

theorem read_paint_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {x : Nat} (hx : x ∈ p.1.1) (a : Nat → Bool) :
    readPaint (moved p h f) a (f x) = readPaint p (a ∘ f) x := by
  simp only [readPaint,colourNumber,pin_image img tri hx,Function.comp_apply]

private theorem free_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {r s : List Nat}
    (names : Listed f r s) (scope : r ⊆ p.1.1) :
    Listed f (free p r) (free (moved p h f) s) := by
  intro y
  constructor
  · intro hy
    obtain ⟨hb,notPin⟩ := mem_free.mp hy
    obtain ⟨z,hz,rfl⟩ := (names y).mp hb
    exact ⟨z,mem_free.mpr ⟨hz,(pin_image img tri (scope hz)).symm.trans notPin⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨live,notPin⟩ := mem_free.mp hz
    exact mem_free.mpr ⟨names.lower live,(pin_image img tri (scope live)).trans notPin⟩

private theorem piece_nodup (p : Input) (x : Nat) : (piece p x).Nodup := by
  rw [piece_eq_component]
  exact (((List.nodup_dedup _).filter _).filter _)

theorem capacity_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) (m k : Nat) (x : Nat) :
    capacity m k (moved p h f) (piece (moved p h f) (f x)) = capacity m k p (piece p x) := by
  let r := piece p x
  let s := piece (moved p h f) (f x)
  have listed : Listed f r s := piece_image img tri x
  have scope : r ⊆ p.1.1 := fun _ hz => (mem_inner.mp (piece_member.mp hz).1).1
  have border : Listed f (boundary p.1 r) (boundary h s) := boundary_image img listed scope
  have outerNames := free_image img tri border (fun _ hz => (mem_boundary.mp hz).1)
  have lengths := listed.length img.injective (piece_nodup p x) (piece_nodup (moved p h f) (f x))
  have widths := outerNames.length img.injective
    ((List.nodup_dedup _).filter _) ((List.nodup_dedup _).filter _)
  change (decide (s.length ≤ m) && decide ((free (moved p h f) (boundary h s)).length ≤ k)) =
    (decide (r.length ≤ m) && decide ((free p (boundary p.1 r)).length ≤ k))
  rw [lengths,widths]

theorem caps_forward_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {m k : Nat}
    (caps : ∀ r ∈ pieces p,capacity m k p r = true) :
    ∀ r ∈ pieces (moved p h f),capacity m k (moved p h f) r = true := by
  intro r hr
  obtain ⟨seed,hseed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨x,hx,rfl⟩ := (inner_image img tri seed).mp hseed
  exact (capacity_image img tri m k x).trans (caps _ (component_is_piece hx))

theorem discover_image {p : Input} {h : Graph} {f : Nat → Nat}
    (img : AdjacencyImage p.1 h f) (tri : Triangle p) {m k : Nat}
    (caps : ∀ r ∈ pieces p,capacity m k p r = true) :
    ∃ summary,discover m k h = some summary :=
  discover_complete (t := (moved p h f).2) (triangle_image img tri) (caps_forward_image img tri caps)

end CanonicalResidual.ColourApexFold.PaletteBoundary
