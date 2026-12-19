import ResidualColourPalettePathsRelabel

namespace CanonicalResidual.ColourApexFold.PalettePaths

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open SignedPairs.PaletteQuotient (equalEdges unequalEdges classOf roots root class_root class_visible root_eq_iff root_spec)

set_option maxHeartbeats 350000

private theorem equal_link {p : Setup} (legs : ∀ x ∈ middles p,legOK p x = true) {u v : Nat} :
    (u,v) ∈ equalEdges (constraints p) ↔ ∃ x ∈ middles p,u = terminal p x ∧ v = terminal p (mate p x) := by
  constructor
  · intro used
    obtain ⟨row,listed,eq⟩ := List.mem_map.mp used
    obtain ⟨opened,sign⟩ := List.mem_filter.mp listed
    rcases List.mem_append.mp (SignedPairs.open_link.mp opened).1 with a | b
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact ⟨x,hx,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      exact (Bool.false_ne_true sign).elim
  · rintro ⟨x,hx,rfl,rfl⟩
    have a := (((picks (legs x hx)).2.2 _).mpr rfl).1
    have b := (((picks (legs _ (mate_involution legs hx).1)).2.2 _).mpr rfl).1
    have present : (terminal p x,terminal p (mate p x),true) ∈ (constraints p).2 :=
      List.mem_append_left _ (List.mem_map_of_mem hx)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨SignedPairs.open_link.mpr ⟨present,a,b⟩,rfl⟩,rfl⟩

private theorem different_link {p : Setup} {u v : Nat} :
    (u,v) ∈ unequalEdges (constraints p) ↔ u ∈ terminals p ∧ v ∈ terminals p ∧ (u,v) ∈ p.1.2 := by
  constructor
  · intro used
    obtain ⟨row,listed,eq⟩ := List.mem_map.mp used
    obtain ⟨opened,sign⟩ := List.mem_filter.mp listed
    obtain ⟨inRaw,liveA,liveB⟩ := SignedPairs.open_link.mp opened
    rcases List.mem_append.mp inRaw with positive | negative
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp positive
      exact (Bool.false_ne_true sign).elim
    · obtain ⟨⟨src,dst⟩,he,rfl⟩ := List.mem_map.mp negative
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      change (src,dst) ∈ (p.1.2.filter (fun e : Edge => (terminals p).contains e.1 && (terminals p).contains e.2)) at he
      exact ⟨liveA,liveB,(List.mem_filter.mp he).1⟩
  · rintro ⟨a,b,edge⟩
    have vtx : (u,v) ∈ (induce p.1 (terminals p)).2 :=
      List.mem_filter.mpr ⟨edge,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩⟩
    have row : (u,v,false) ∈ (constraints p).2 := List.mem_append_right _ (List.mem_map_of_mem vtx)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨SignedPairs.open_link.mpr ⟨row,a,b⟩,rfl⟩,rfl⟩

private theorem equal_link_image {p q : Setup} {f : Nat → Nat} (img : SetupImage p q f)
    (shell : Shell p) (old : ∀ x ∈ middles p,legOK p x = true) (new : ∀ x ∈ middles q,legOK q x = true)
    (u v : Nat) :
    (f u,f v) ∈ equalEdges (constraints q) ↔ (u,v) ∈ equalEdges (constraints p) := by
  rw [equal_link new,equal_link old]
  have transfer {x : Nat} (hx : x ∈ middles p) :
      terminal q (f x) = f (terminal p x) ∧ terminal q (mate q (f x)) = f (terminal p (mate p x)) := by
    obtain ⟨_,_,mateHere,termHere⟩ := img.leg_image shell old hx
    exact ⟨termHere,mateHere ▸ (img.leg_image shell old (mate_involution old hx).1).2.2.2⟩
  constructor
  · rintro ⟨y,hy,left,right⟩
    obtain ⟨x,hx,rfl⟩ := (img.middles_image shell y).mp hy
    exact ⟨x,hx,img.graph.injective (left.trans (transfer hx).1),img.graph.injective (right.trans (transfer hx).2)⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨f x,(img.middles_image shell).lower hx,(transfer hx).1.symm,(transfer hx).2.symm⟩

private theorem equal_walk_image {p q : Setup} {f : Nat → Nat} (img : SetupImage p q f)
    (oldReady : ready p = true) (u v : Nat) :
    Merge.Walk (equalEdges (constraints q)) (f u) (f v) ↔ Merge.Walk (equalEdges (constraints p)) u v := by
  classical
  obtain ⟨shell,old,_⟩ := ready_exact.mp oldReady
  have new := (ready_exact.mp (img.ready_image oldReady)).2.1
  have arc (x y : Nat) : Merge.Arc (equalEdges (constraints q)) (f x) (f y) ↔
      Merge.Arc (equalEdges (constraints p)) x y :=
    or_congr (equal_link_image img shell old new x y) (equal_link_image img shell old new y x)
  have terminals (x y : Nat) (h : Merge.Arc (equalEdges (constraints q)) x y) :
      x ∈ PalettePaths.terminals q ∧ y ∈ PalettePaths.terminals q :=
    h.elim (fun hit => SignedPairs.PaletteQuotient.equal_scoped hit)
      (fun hit => let a := SignedPairs.PaletteQuotient.equal_scoped hit; ⟨a.2,a.1⟩)
  have invert : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun img.graph.injective
  have pull : ∀ x y,Merge.Arc (equalEdges (constraints q)) x y →
      Merge.Arc (equalEdges (constraints p)) (Function.invFun f x) (Function.invFun f y) := by
    intro x y h
    obtain ⟨a,_,rfl⟩ := (img.terminals_image shell x).mp (terminals x y h).1
    obtain ⟨b,_,rfl⟩ := (img.terminals_image shell y).mp (terminals _ _ h).2
    rw [invert a,invert b]
    exact (arc a b).mp h
  constructor
  · intro path
    have lifted : Merge.Walk (equalEdges (constraints p)) (Function.invFun f (f u)) (Function.invFun f (f v)) :=
      Relation.ReflTransGen.lift (Function.invFun f) pull _ _ path
    rwa [invert u,invert v] at lifted
  · exact Relation.ReflTransGen.lift f (fun x y => (arc x y).mpr) _ _

private def representative (p : Setup) (x : Nat) : Nat := classOf (roots (constraints p)) x

private theorem representative_live {p : Setup} {x : Nat} (hx : x ∈ terminals p) :
    representative p x ∈ (reduced p).1 := class_visible (p := constraints p) hx

private theorem representative_eq {p : Setup} {x y : Nat} (hx : x ∈ terminals p) (hy : y ∈ terminals p) :
    representative p x = representative p y ↔ Merge.Walk (equalEdges (constraints p)) x y := by
  rw [representative,representative,class_root (p := constraints p) hx,class_root (p := constraints p) hy]
  exact root_eq_iff _ (names := (constraints p).1) hx hy

private theorem kept_representatives {p : Setup} {x : Nat} (hx : x ∈ (reduced p).1) :
    x ∈ terminals p ∧ representative p x = x := by
  change x ∈ ((roots (constraints p)).map Prod.snd).dedup at hx
  obtain ⟨row,hrow,hx⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
  obtain ⟨start,hs,rfl⟩ := List.mem_map.mp hrow
  change root (terminals p) (equalEdges (constraints p)) start = x at hx
  obtain ⟨live,path⟩ := root_spec (equalEdges (constraints p)) hs
  have hxLive : x ∈ terminals p := hx ▸ live
  have go : Merge.Walk (equalEdges (constraints p)) start x := hx ▸ path
  exact ⟨hxLive,((representative_eq hs hxLive).mpr go).symm.trans ((class_root hs).trans hx)⟩

private theorem reduced_unique (p : Setup) : (reduced p).1.Nodup := List.nodup_dedup _

private theorem reduced_adjacent {p : Setup} {x y : Nat} :
    adjacent (reduced p) x y = true ↔ ∃ a ∈ terminals p,∃ b ∈ terminals p,
      x = representative p a ∧ y = representative p b ∧ adjacent p.1 a b = true := by
  have ordered (x y : Nat) : (x,y) ∈ (reduced p).2 ↔ ∃ a ∈ terminals p,∃ b ∈ terminals p,
      x = representative p a ∧ y = representative p b ∧ (a,b) ∈ p.1.2 := by
    change (x,y) ∈ (unequalEdges (constraints p)).map
      (fun e : Edge => (representative p e.1,representative p e.2)) ↔ _
    constructor
    · intro edge
      obtain ⟨⟨a,b⟩,he,eq⟩ := List.mem_map.mp edge
      obtain ⟨ha,hb,inG⟩ := different_link.mp he
      exact ⟨a,ha,b,hb,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm,inG⟩
    · rintro ⟨a,ha,b,hb,rfl,rfl,edge⟩
      exact List.mem_map.mpr ⟨(a,b),different_link.mpr ⟨ha,hb,edge⟩,rfl⟩
  rw [adjacent_iff]
  constructor
  · intro hit
    rcases hit with ab | ba
    · obtain ⟨a,ha,b,hb,one,two,edge⟩ := (ordered x y).mp ab
      exact ⟨a,ha,b,hb,one,two,adjacent_iff.mpr (.inl edge)⟩
    · obtain ⟨a,ha,b,hb,one,two,edge⟩ := (ordered y x).mp ba
      exact ⟨b,hb,a,ha,two,one,adjacent_iff.mpr (.inr edge)⟩
  · rintro ⟨a,ha,b,hb,one,two,edge⟩
    exact (adjacent_iff.mp edge).imp (fun ab => (ordered x y).mpr ⟨a,ha,b,hb,one,two,ab⟩)
      (fun ba => (ordered y x).mpr ⟨b,hb,a,ha,two,one,ba⟩)

theorem reduced_image {p q : Setup} {f : Nat → Nat} (img : SetupImage p q f) (oldReady : ready p = true) :
    ∃ move,TileKeys.Renames (reduced p) (reduced q) move := by
  let move := representative q ∘ f
  have shell := (ready_exact.mp oldReady).1
  have terms := img.terminals_image shell
  have connect (x y : Nat) (hx : x ∈ terminals p) (hy : y ∈ terminals p) :
      move x = move y ↔ representative p x = representative p y :=
    (representative_eq (terms.lower hx) (terms.lower hy)).trans
      ((equal_walk_image img oldReady x y).trans (representative_eq hx hy).symm)
  have live (x : Nat) (hx : x ∈ (reduced p).1) : move x ∈ (reduced q).1 :=
    representative_live (terms.lower (kept_representatives hx).1)
  have distinct (x : Nat) (hx : x ∈ (reduced p).1) (y : Nat) (hy : y ∈ (reduced p).1)
      (eq : move x = move y) : x = y := by
    obtain ⟨tx,fixX⟩ := kept_representatives hx
    obtain ⟨ty,fixY⟩ := kept_representatives hy
    exact fixX.symm.trans (((connect x y tx ty).mp eq).trans fixY)
  refine ⟨move,⟨?_,distinct,?_⟩⟩
  · apply (List.perm_ext_iff_of_nodup ((reduced_unique p).map_on distinct) (reduced_unique q)).mpr
    intro y
    constructor
    · intro listed
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
      exact live x hx
    · intro listed
      obtain ⟨ty,eq⟩ := kept_representatives listed
      obtain ⟨x,hx,rfl⟩ := (terms y).mp ty
      have origin := representative_live hx
      obtain ⟨t,own⟩ := kept_representatives origin
      have equal := (connect (representative p x) x t hx).mpr own
      exact List.mem_map.mpr ⟨_,origin,equal.trans eq⟩
  · intro x hx y hy
    obtain ⟨tx,fixX⟩ := kept_representatives hx
    obtain ⟨ty,fixY⟩ := kept_representatives hy
    have inGraph (a : Nat) (ha : a ∈ terminals p) : a ∈ p.1.1 :=
      (mem_others.mp (mem_terminals.mp ha).1).1
    apply Bool.eq_iff_iff.mpr
    rw [reduced_adjacent,reduced_adjacent]
    constructor
    · rintro ⟨a,ha,b,hb,ax,by_,hit⟩
      exact ⟨f a,terms.lower ha,f b,terms.lower hb,
        (connect x a tx ha).mpr (fixX.trans ax),(connect y b ty hb).mpr (fixY.trans by_),
        (img.graph.edges a (inGraph a ha) b (inGraph b hb)).trans hit⟩
    · rintro ⟨u,hu,v,hv,ux,vy,hit⟩
      obtain ⟨a,ha,rfl⟩ := (terms u).mp hu
      obtain ⟨b,hb,rfl⟩ := (terms v).mp hv
      exact ⟨a,ha,b,hb,fixX.symm.trans ((connect x a tx ha).mp ux),fixY.symm.trans ((connect y b ty hb).mp vy),
        (img.graph.edges a (inGraph a ha) b (inGraph b hb)).symm.trans hit⟩

end CanonicalResidual.ColourApexFold.PalettePaths
