import ResidualColourPalettePathsDiscovery

namespace CanonicalResidual.ColourApexFold.PalettePaths

/-! The detector reads adjacency and distinct members of lists. The lists may be
    reordered and the input vertex list may contain duplicates. -/
def Listed {α β : Type} (f : α → β) (xs : List α) (ys : List β) : Prop :=
  ∀ y, y ∈ ys ↔ ∃ x ∈ xs, y = f x

namespace Listed

theorem lower {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (h : Listed f xs ys) {x : α} (hx : x ∈ xs) : f x ∈ ys :=
  (h _).mpr ⟨x,hx,rfl⟩

theorem at_image {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (h : Listed f xs ys) (injective : Function.Injective f) (x : α) : f x ∈ ys ↔ x ∈ xs := by
  constructor
  · intro there
    obtain ⟨y,hy,same⟩ := (h _).mp there
    exact (injective same).symm ▸ hy
  · exact h.lower

theorem append {α β : Type} {f : α → β} {xs zs : List α} {ys ws : List β}
    (h : Listed f xs ys) (k : Listed f zs ws) : Listed f (xs ++ zs) (ys ++ ws) := by
  intro y
  rw [List.mem_append,h,k]
  constructor
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨x,List.mem_append_left _ hx,rfl⟩
    · exact ⟨x,List.mem_append_right _ hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (List.mem_append.mp hx).imp (fun hit => ⟨x,hit,rfl⟩) (fun hit => ⟨x,hit,rfl⟩)

theorem length {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (h : Listed f xs ys) (injective : Function.Injective f) (src : xs.Nodup) (dst : ys.Nodup) :
    ys.length = xs.length := by
  have same (y : β) : y ∈ xs.map f ↔ y ∈ ys := by
    simpa only [List.mem_map,eq_comm] using (h y).symm
  have hi := (src.map injective).length_le_of_subset (fun x => (same x).mp)
  have lo := dst.length_le_of_subset (fun x => (same x).mpr)
  simpa only [List.length_map] using Nat.le_antisymm lo hi

end Listed

structure AdjacencyImage (g h : Graph) (move : Nat → Nat) : Prop where
  injective : Function.Injective move
  names : Listed move g.1 h.1
  edges : ∀ x ∈ g.1,∀ y ∈ g.1,adjacent h (move x) (move y) = adjacent g x y

theorem image_degree {g h : Graph} {move : Nat → Nat} (img : AdjacencyImage g h move)
    {x : Nat} (hx : x ∈ g.1) : CrownRecovery.degree h (move x) = CrownRecovery.degree g x := by
  have hits : Listed move (CrownRecovery.neighbours g x) (CrownRecovery.neighbours h (move x)) := by
    intro y
    simp only [CrownRecovery.mem_neighbours]
    constructor
    · rintro ⟨live,edge⟩
      obtain ⟨j,hj,rfl⟩ := (img.names y).mp live
      exact ⟨j,⟨hj,(img.edges x hx j hj).symm.trans edge⟩,rfl⟩
    · rintro ⟨j,⟨hj,edge⟩,rfl⟩
      exact ⟨img.names.lower hj,(img.edges x hx j hj).trans edge⟩
  exact hits.length img.injective (CrownRecovery.neighbours_unique ..) (CrownRecovery.neighbours_unique ..)

def edgeImage (f : Nat → Nat) (e : Edge) : Edge := (f e.1,f e.2)

theorem edge_image_injective {f : Nat → Nat} (h : Function.Injective f) :
    Function.Injective (edgeImage f) := fun _ _ same =>
  Prod.ext (h (congrArg Prod.fst same)) (h (congrArg Prod.snd same))

structure SetupImage (old new : Setup) (move : Nat → Nat) : Prop where
  graph : AdjacencyImage old.1 new.1 move
  anchors : Listed move (slots old.2.1) (slots new.2.1)
  stems : Listed move (slots old.2.2) (slots new.2.2)
  links : Listed (edgeImage move) (links old) (links new)

namespace SetupImage

theorem anchor_live {p : Setup} (shell : Shell p) {x : Nat} (h : x ∈ slots p.2.1) : x ∈ p.1.1 :=
  shell.live (List.mem_append_left _ h)

theorem stem_live {p : Setup} (shell : Shell p) {x : Nat} (h : x ∈ slots p.2.2) : x ∈ p.1.1 :=
  shell.live (List.mem_append_right _ h)

theorem link_index {p : Setup} {e : Edge} (h : e ∈ PalettePaths.links p) :
    ∃ i : Hue,e = (slot p.2.1 i,slot p.2.2 i) := by
  rcases List.mem_cons.mp h with hit | tail
  · exact ⟨0,hit⟩
  · rcases List.mem_pair.mp tail with hit | hit
    · exact ⟨1,hit⟩
    · exact ⟨2,hit⟩

theorem link_names {p : Setup} {e : Edge} (h : e ∈ PalettePaths.links p) :
    e.1 ∈ slots p.2.1 ∧ e.2 ∈ slots p.2.2 := by
  obtain ⟨i,rfl⟩ := link_index h
  exact ⟨slots_full.mpr ⟨i,rfl⟩,slots_full.mpr ⟨i,rfl⟩⟩

theorem others_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) :
    Listed f (others p) (others q) := by
  intro z
  constructor
  · intro member
    obtain ⟨live,na,ns⟩ := mem_others.mp member
    obtain ⟨v,hv,rfl⟩ := (h.graph.names z).mp live
    exact ⟨v,mem_others.mpr ⟨hv,fun hit => na (h.anchors.lower hit),fun hit => ns (h.stems.lower hit)⟩,rfl⟩
  · rintro ⟨v,member,rfl⟩
    obtain ⟨live,na,ns⟩ := mem_others.mp member
    exact mem_others.mpr ⟨h.graph.names.lower live,
      fun hit => na ((h.anchors.at_image h.graph.injective _).mp hit),
      fun hit => ns ((h.stems.at_image h.graph.injective _).mp hit)⟩

private theorem shell_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) (shell : Shell p) : Shell q := by
  have names := h.anchors.append h.stems
  have apart {x y : Nat} : (f x != f y) = (x != y) :=
    Bool.eq_iff_iff.mpr (by
      simp only [bne_iff_ne]
      exact ⟨fun different eq => different (congrArg f eq),fun different eq => different (h.graph.injective eq)⟩)
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (names y).mp hy
    exact h.graph.names.lower (shell.live hx)
  · apply List.nodup_iff_le_length_dedup.mpr
    have sub : (slots p.2.1 ++ slots p.2.2).map f ⊆ (slots q.2.1 ++ slots q.2.2).dedup := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact List.mem_dedup.mpr (names.lower hx)
    have le := (shell.unique.map h.graph.injective).length_le_of_subset sub
    have same : (slots q.2.1 ++ slots q.2.2).length = (slots p.2.1 ++ slots p.2.2).length := rfl
    simpa only [List.length_map,← same] using le
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (h.anchors a).mp ha
    obtain ⟨y,hy,rfl⟩ := (h.anchors b).mp hb
    rw [h.graph.edges x (anchor_live shell hx) y (anchor_live shell hy),shell.clique x hx y hy,apart]
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (h.stems a).mp ha
    obtain ⟨y,hy,rfl⟩ := (h.stems b).mp hb
    rw [h.graph.edges x (stem_live shell hx) y (stem_live shell hy),shell.independent x hx y hy]
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (h.links a).mp ha
    obtain ⟨y,hy,rfl⟩ := (h.links b).mp hb
    change adjacent q.1 (f x.2) (f y.1) = (f x.1 != f y.1)
    rw [h.graph.edges x.2 (stem_live shell (link_names hx).2) y.1 (anchor_live shell (link_names hy).1),
      shell.paired x hx y hy,apart]
  · intro v hv a ha
    obtain ⟨x,hx,rfl⟩ := (h.others_image v).mp hv
    obtain ⟨y,hy,rfl⟩ := (h.anchors a).mp ha
    rw [h.graph.edges x (mem_others.mp hx).1 y (anchor_live shell hy),shell.outside x hx y hy]

theorem middles_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) (shell : Shell p) :
    Listed f (middles p) (middles q) := by
  intro z
  constructor
  · intro member
    obtain ⟨ho,s,hs,hit⟩ := mem_middles.mp member
    obtain ⟨x,hx,rfl⟩ := (h.others_image z).mp ho
    obtain ⟨y,hy,rfl⟩ := (h.stems s).mp hs
    exact ⟨x,mem_middles.mpr ⟨hx,y,hy,(h.graph.edges x (mem_others.mp hx).1 y (stem_live shell hy)).symm.trans hit⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ho,y,hy,hit⟩ := mem_middles.mp hx
    exact mem_middles.mpr ⟨h.others_image.lower ho,f y,h.stems.lower hy,
      (h.graph.edges x (mem_others.mp ho).1 y (stem_live shell hy)).trans hit⟩

theorem terminals_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) (shell : Shell p) :
    Listed f (terminals p) (terminals q) := by
  intro z
  constructor
  · intro member
    obtain ⟨ho,hm⟩ := mem_terminals.mp member
    obtain ⟨x,hx,rfl⟩ := (h.others_image z).mp ho
    exact ⟨x,mem_terminals.mpr ⟨hx,fun hit => hm ((h.middles_image shell).lower hit)⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ho,hm⟩ := mem_terminals.mp hx
    exact mem_terminals.mpr ⟨h.others_image.lower ho,fun hit => hm
      (((h.middles_image shell).at_image h.graph.injective _).mp hit)⟩

private theorem single_read {g h : Graph} {f : Nat → Nat} (image : AdjacencyImage g h f)
    {xs ys : List Nat} (listing : Listed f xs ys) (scope : xs ⊆ g.1)
    (nodup : ys.Nodup) {x old : Nat} (hx : x ∈ g.1)
    (only : ∀ y, y ∈ xs ∧ adjacent g x y = true ↔ y = old) :
    (near h ys (f x)).length = 1 ∧ pick h ys (f x) = f old := by
  have here (y : Nat) : y ∈ near h ys (f x) ↔ y = f old := by
    simp only [near,List.mem_filter]
    constructor
    · rintro ⟨live,edge⟩
      obtain ⟨z,hz,rfl⟩ := (listing y).mp live
      exact congrArg f ((only z).mp ⟨hz,(image.edges x hx z (scope hz)).symm.trans edge⟩)
    · rintro rfl
      obtain ⟨live,edge⟩ := (only old).mpr rfl
      exact ⟨listing.lower live,(image.edges x hx old (scope live)).trans edge⟩
  have same : Listed id [f old] (near h ys (f x)) := by
    intro y
    simp only [here,List.mem_singleton,id_eq]
    exact ⟨fun e => ⟨_,rfl,e⟩,fun ⟨_,a,b⟩ => b.trans a⟩
  have count := same.length Function.injective_id (List.nodup_singleton _) (nodup.filter _)
  unfold pick
  cases result : ys.find? (adjacent h (f x)) with
  | none =>
    have hit := List.mem_filter.mp ((here (f old)).mpr rfl)
    exact ((List.find?_eq_none.mp result _ hit.1) hit.2).elim
  | some found =>
    exact ⟨count,(here found).mp (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some result,List.find?_some result⟩)⟩

theorem leg_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) (shell : Shell p)
    (all : ∀ x ∈ middles p,legOK p x = true) {v : Nat} (hv : v ∈ middles p) :
    legOK q (f v) = true ∧ stemAt q (f v) = f (stemAt p v) ∧ mate q (f v) = f (mate p v) ∧
      terminal q (f v) = f (terminal p v) := by
  have newShell := shell_image h shell
  have st := (List.nodup_append.mp newShell.unique).2.1
  have ot : (others q).Nodup := (List.nodup_dedup _).filter _
  have mi : (middles q).Nodup := ot.filter _
  have te : (terminals q).Nodup := ot.filter _
  have source (x : Nat) (hx : x ∈ middles p) := (mem_others.mp (mem_middles.mp hx).1).1
  obtain ⟨s,m,t⟩ := picks (all v hv)
  obtain ⟨cs,rs⟩ := single_read h.graph h.stems (fun _ => stem_live shell) st (source v hv) s
  obtain ⟨cm,rm⟩ := single_read h.graph (h.middles_image shell) source mi (source v hv) m
  obtain ⟨ct,rt⟩ := single_read h.graph (h.terminals_image shell)
    (fun _ hx => (mem_others.mp (mem_terminals.mp hx).1).1) te (source v hv) t
  have oldMate := (mate_involution all hv).1
  have ms := (picks (all _ oldMate)).1
  obtain ⟨_,ms⟩ := single_read h.graph h.stems (fun _ => stem_live shell) st (source _ oldMate) ms
  refine ⟨leg_exact.mpr ⟨cs,cm,ct,?_⟩,rs,rm,rt⟩
  rw [show stemAt q (f v) = f (stemAt p v) from rs,show mate q (f v) = f (mate p v) from rm,
    show stemAt q (f (mate p v)) = f (stemAt p (mate p v)) from ms]
  exact fun same => (leg_exact.mp (all v hv)).2.2.2 (h.graph.injective same)

theorem ready_image {p q : Setup} {f : Nat → Nat} (h : SetupImage p q f) (oldReady : ready p = true) :
    ready q = true := by
  obtain ⟨shell,legs,banks⟩ := ready_exact.mp oldReady
  refine ready_exact.mpr ⟨shell_image h shell,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (h.middles_image shell u).mp hu
    exact (h.leg_image shell legs hx).1
  · intro u hu
    apply bank_exact.mpr
    intro s hs t ht off
    obtain ⟨x,hx,rfl⟩ := (h.middles_image shell u).mp hu
    obtain ⟨a,ha,rfl⟩ := (h.stems s).mp hs
    obtain ⟨b,hb,rfl⟩ := (h.stems t).mp ht
    obtain ⟨w,hw,tx,tm,sm,sw⟩ := bank_exact.mp (banks x hx) a ha b hb (fun e => off (congrArg f e))
    obtain ⟨_,_,mx,rx⟩ := h.leg_image shell legs hx
    obtain ⟨_,rwStem,mw,rwTerm⟩ := h.leg_image shell legs hw
    obtain ⟨_,_,_,rxMate⟩ := h.leg_image shell legs (mate_involution legs hx).1
    obtain ⟨_,rwMateStem,_,rwMateTerm⟩ := h.leg_image shell legs (mate_involution legs hw).1
    exact ⟨f w,(h.middles_image shell).lower hw,
      by rw [rwTerm,rx,tx],by rw [mw,mx,rwMateTerm,rxMate,tm],by rw [mw,rwMateStem,sm],by rw [rwStem,sw]⟩

end SetupImage

end CanonicalResidual.ColourApexFold.PalettePaths
