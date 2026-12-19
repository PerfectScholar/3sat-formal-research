import ResidualColourPalettePathsGeometry

namespace CanonicalResidual.ColourApexFold.PalettePaths

open CrownSideThreshold (Site wrapped anchorSites region anchor_sites_iff stem_sites_iff
  interior_site_cases name_injective first last rule_colours rule_complete)
open CrownSideThreshold.Site
open CrownSideThreshold renaming name -> siteName
open CrownRecovery (degree)

set_option maxHeartbeats 1200000

private def fixedAnchors : Trio := (siteName (anchor 0),siteName (anchor 1),siteName (anchor 2))
private def fixedStems : Trio := (siteName (stem 0),siteName (stem 1),siteName (stem 2))
private def fixed (g : Graph) : Setup := (wrapped g,fixedAnchors,fixedStems)

private theorem in_anchors {x : Nat} : x ∈ slots fixedAnchors ↔ ∃ c : Hue,x = siteName (anchor c) := by
  constructor
  · intro listed
    obtain ⟨c,eq⟩ := slots_full.mp listed
    exact ⟨c,eq.trans (by fin_cases c <;> rfl)⟩
  · rintro ⟨c,rfl⟩
    exact slots_full.mpr ⟨c,by fin_cases c <;> rfl⟩

private theorem in_stems {x : Nat} : x ∈ slots fixedStems ↔ ∃ c : Hue,x = siteName (stem c) := by
  constructor
  · intro listed
    obtain ⟨c,eq⟩ := slots_full.mp listed
    exact ⟨c,eq.trans (by fin_cases c <;> rfl)⟩
  · rintro ⟨c,rfl⟩
    exact slots_full.mpr ⟨c,by fin_cases c <;> rfl⟩

private theorem typed_link {g : Graph} {e : Edge} (he : e ∈ links (fixed g)) :
    ∃ c : Hue,e = (siteName (anchor c),siteName (stem c)) := by
  rcases List.mem_cons.mp he with h | tail
  · exact ⟨0,h⟩
  · rcases List.mem_pair.mp tail with h | h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem branch_anchors {g : Graph} {v : Nat} (hv : v ∈ g.1) : anchors (wrapped g) = slots fixedAnchors := by
  have noAnchor {c : Hue} : siteName (anchor c) ∉ region g := by
    intro hit
    obtain ⟨x,mapped,eq⟩ := List.mem_map.mp hit
    have eq' : x = anchor c := name_injective eq
    subst x
    rcases List.mem_append.mp mapped with mem | mem
    · exact (stem_sites_iff.mp mem).elim
    · obtain ⟨_,_,eq | eq | ⟨_,eq | eq⟩⟩ := interior_site_cases.mp mem
      all_goals exact Site.noConfusion eq
  have rejects {x : Nat} (hit : x ∈ (region g).dedup) : (degree (wrapped g) x == 4) ≠ true := by
    intro four
    have ok : x ∈ anchors (wrapped g) := List.mem_filter.mpr ⟨List.mem_dedup.mpr
      (List.mem_append_right (anchorSites.map siteName) (List.mem_dedup.mp hit)),four⟩
    obtain ⟨c,rfl⟩ := (anchors_are_raw hv).mp ok
    exact noAnchor (List.mem_dedup.mp hit)
  change ((siteName (anchor 0) :: siteName (anchor 1) :: siteName (anchor 2) :: region g).dedup.filter
    (fun x => degree (wrapped g) x == 4)) = _
  have zero : siteName (anchor 0) ∉ siteName (anchor 1) :: siteName (anchor 2) :: region g := by
    simp [List.mem_cons,noAnchor (c := 0),show siteName (anchor 0) ≠ siteName (anchor 1) from by decide,
      show siteName (anchor 0) ≠ siteName (anchor 2) from by decide]
  have one : siteName (anchor 1) ∉ siteName (anchor 2) :: region g := by
    simp [List.mem_cons,noAnchor (c := 1),show siteName (anchor 1) ≠ siteName (anchor 2) from by decide]
  rw [List.dedup_cons_of_notMem zero,List.dedup_cons_of_notMem one,List.dedup_cons_of_notMem (noAnchor (c := 2))]
  simp only [List.filter_cons,anchor_degree,beq_self_eq_true,ite_true,List.filter_eq_nil_iff.mpr (fun _ => rejects)]
  rfl

private theorem anchor_profile (g : Graph) (c d : Hue) :
    adjacent (wrapped g) (siteName (anchor c)) (siteName (anchor d)) = (siteName (anchor c) != siteName (anchor d)) := by
  apply Bool.eq_iff_iff.mpr
  rw [anchor_adjacency,bne_iff_ne]
  simp only [Site.anchor.injEq,reduceCtorEq,or_false]
  constructor
  · rintro ⟨_,off,rfl⟩ same
    exact off (Site.anchor.inj (name_injective same))
  · intro off
    exact ⟨d,fun h => off (congrArg (fun e => siteName (anchor e)) h),rfl⟩

private theorem stem_profile (g : Graph) (c d : Hue) :
    adjacent (wrapped g) (siteName (stem c)) (siteName (anchor d)) = (siteName (anchor c) != siteName (anchor d)) := by
  rw [adjacent_symm]
  apply Bool.eq_iff_iff.mpr
  rw [anchor_adjacency,bne_iff_ne]
  simp only [Site.stem.injEq,reduceCtorEq,false_or]
  constructor
  · rintro ⟨_,off,rfl⟩ same
    exact off ((Site.anchor.inj (name_injective same)).symm)
  · intro off
    exact ⟨c,fun h => off (congrArg (fun e => siteName (anchor e)) h.symm),rfl⟩

private theorem away_anchor {g : Graph} {c : Hue} {x : Site}
    (ha : ∀ d : Hue,x ≠ anchor d) (hs : ∀ d : Hue,x ≠ stem d) :
    adjacent (wrapped g) (siteName x) (siteName (anchor c)) = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  obtain ⟨d,_,same | same⟩ := anchor_adjacency.mp ((adjacent_symm ..).trans edge)
  · exact ha d same
  · exact hs d same

private theorem stem_hit (g : Graph) (c : Hue) :
    stemFor (wrapped g) (slots fixedAnchors) (siteName (anchor c)) = siteName (stem c) := by
  have genuine : fitsStem (wrapped g) (slots fixedAnchors) (siteName (anchor c)) (siteName (stem c)) = true := by
    simp only [fitsStem,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,beq_iff_eq]
    refine ⟨?_,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro found
      have h := List.contains_iff_mem.mp found
      obtain ⟨d,contra⟩ := in_anchors.mp h
      exact Site.noConfusion (name_injective contra)
    · intro b listed
      obtain ⟨d,rfl⟩ := in_anchors.mp listed
      exact stem_profile g c d
  unfold stemFor
  cases found : (wrapped g).1.find? (fitsStem (wrapped g) (slots fixedAnchors) (siteName (anchor c))) with
  | none => exact ((List.find?_eq_none.mp found _ (stem_live g c)) genuine).elim
  | some x =>
    have live := List.mem_of_find?_eq_some found
    have feature := List.find?_some found
    simp only [fitsStem,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at feature
    have different : ∃ d : Hue,d ≠ c := by fin_cases c <;> decide
    obtain ⟨d,off⟩ := different
    have enabled : (siteName (anchor c) != siteName (anchor d)) = true :=
      bne_iff_ne.mpr (fun eq => off ((Site.anchor.inj (name_injective eq)).symm))
    have touches := (feature.2 _ (in_anchors.mpr ⟨d,rfl⟩)).trans enabled
    rcases live_sites.mp live with ⟨a,rfl⟩ | ⟨s,rfl⟩ | ⟨v,_,rfl | rfl | ⟨i,rfl | rfl⟩⟩
    · exact (Bool.false_ne_true (feature.1.symm.trans
        (List.contains_iff_mem.mpr (in_anchors.mpr ⟨a,rfl⟩)))).elim
    · by_cases aligned : s = c
      · subst s
        rfl
      · have pattern := feature.2 _ (in_anchors.mpr ⟨s,rfl⟩)
        rw [stem_profile] at pattern
        exact (aligned ((Site.anchor.inj (name_injective (beq_iff_eq.mp
          (show (siteName (anchor c) == siteName (anchor s)) = true from by simpa using pattern)))).symm)).elim
    all_goals
      exact (Bool.false_ne_true
        ((away_anchor (g := g) (c := d) (by intro e; simp) (by intro e; simp)).symm.trans touches)).elim

private theorem assembled {g : Graph} {v : Nat} (hv : v ∈ g.1) : assemble (wrapped g) = some (fixed g) := by
  rw [assemble,branch_anchors hv]
  change some (wrapped g,fixedAnchors,(stemFor (wrapped g) (slots fixedAnchors) (siteName (anchor 0)),
    stemFor (wrapped g) (slots fixedAnchors) (siteName (anchor 1)),
    stemFor (wrapped g) (slots fixedAnchors) (siteName (anchor 2)))) = _
  rw [show fixed g = (wrapped g,fixedAnchors,fixedStems) from rfl]
  simp only [stem_hit,fixedStems]

private theorem wrapped_shell (g : Graph) : Shell (fixed g) := by
  constructor
  · intro x listed
    rcases List.mem_append.mp listed with a | s
    · obtain ⟨c,rfl⟩ := in_anchors.mp a
      exact anchor_live g c
    · obtain ⟨c,rfl⟩ := in_stems.mp s
      exact stem_live g c
  · change (slots fixedAnchors ++ slots fixedStems).Nodup
    decide
  · intro x hx y hy
    obtain ⟨c,rfl⟩ := in_anchors.mp hx
    obtain ⟨d,rfl⟩ := in_anchors.mp hy
    exact anchor_profile g c d
  · intro x hx y hy
    exact CrownSideThreshold.independent_stems g x (CrownSideThreshold.stems_are_three.mpr (in_stems.mp hx))
      y (CrownSideThreshold.stems_are_three.mpr (in_stems.mp hy))
  · intro e he f hf
    obtain ⟨c,rfl⟩ := typed_link he
    obtain ⟨d,rfl⟩ := typed_link hf
    exact stem_profile g c d
  · intro x hx a ha
    obtain ⟨d,rfl⟩ := in_anchors.mp ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_others.mp hx).1
    exact away_anchor
      (fun c eq => (mem_others.mp hx).2.1 (in_anchors.mpr ⟨c,congrArg siteName eq⟩))
      (fun c eq => (mem_others.mp hx).2.2 (in_stems.mpr ⟨c,congrArg siteName eq⟩))

private theorem site_other {g : Graph} {s : Site} (live : siteName s ∈ (wrapped g).1)
    (ha : ∀ d : Hue,s ≠ anchor d) (hs : ∀ d : Hue,s ≠ stem d) : siteName s ∈ others (fixed g) :=
  mem_others.mpr ⟨live,(fun hit => let ⟨d,eq⟩ := in_anchors.mp hit; ha d (name_injective eq)),
    (fun hit => let ⟨d,eq⟩ := in_stems.mp hit; hs d (name_injective eq))⟩

private theorem r_mid {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    siteName (middleR v i) ∈ middles (fixed g) :=
  mem_middles.mpr ⟨site_other (middleR_live hv i) (by intro d; simp) (by intro d; simp),
    _,in_stems.mpr ⟨last i,rfl⟩,(middleR_adj hv).mpr (.inr (.inr rfl))⟩

private theorem l_mid {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    siteName (middleL v i) ∈ middles (fixed g) :=
  mem_middles.mpr ⟨site_other (middleL_live hv i) (by intro d; simp) (by intro d; simp),
    _,in_stems.mpr ⟨first i,rfl⟩,(middleL_adj hv).mpr (.inr (.inr rfl))⟩

private theorem no_stem_middle {g : Graph} (d : Hue) : siteName (stem d) ∉ middles (fixed g) :=
  fun h => (mem_others.mp (mem_middles.mp h).1).2.2 (in_stems.mpr ⟨d,rfl⟩)

private theorem no_stem_terminal {g : Graph} (d : Hue) : siteName (stem d) ∉ terminals (fixed g) :=
  fun h => (mem_others.mp (mem_terminals.mp h).1).2.2 (in_stems.mpr ⟨d,rfl⟩)

private theorem is_terminal {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    siteName (left v) ∈ terminals (fixed g) ∧ siteName (right v) ∈ terminals (fixed g) := by
  constructor
  · refine mem_terminals.mpr ⟨site_other (left_live hv) (by intro d; simp) (by intro d; simp),?_⟩
    intro hit
    obtain ⟨_,s,ss,edge⟩ := mem_middles.mp hit
    obtain ⟨d,rfl⟩ := in_stems.mp ss
    exact Bool.false_ne_true ((stem_regular (g := g) (v := v) (c := d)).1.symm.trans ((adjacent_symm ..).trans edge))
  · refine mem_terminals.mpr ⟨site_other (right_live hv) (by intro d; simp) (by intro d; simp),?_⟩
    intro hit
    obtain ⟨_,s,ss,edge⟩ := mem_middles.mp hit
    obtain ⟨d,rfl⟩ := in_stems.mp ss
    exact Bool.false_ne_true ((stem_regular (g := g) (v := v) (c := d)).2.symm.trans ((adjacent_symm ..).trans edge))

private theorem no_mid_terminal {p : Setup} {x : Nat} (hx : x ∈ middles p) : x ∉ terminals p :=
  fun h => (mem_terminals.mp h).2 hx

private theorem branch_mid_forms {g : Graph} {x : Nat} (hx : x ∈ middles (fixed g)) :
    ∃ v ∈ g.1, ∃ i : Rule, x = siteName (middleR v i) ∨ x = siteName (middleL v i) := by
  obtain ⟨live,ha,hs⟩ := mem_others.mp (mem_middles.mp hx).1
  rcases live_sites.mp live with ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨v,hv,rfl | rfl | ⟨i,hit⟩⟩
  · exact (ha (in_anchors.mpr ⟨c,rfl⟩)).elim
  · exact (hs (in_stems.mpr ⟨c,rfl⟩)).elim
  · exact (no_mid_terminal hx (is_terminal hv).1).elim
  · exact (no_mid_terminal hx (is_terminal hv).2).elim
  · exact ⟨v,hv,i,hit⟩

private theorem singleton_read {g : Graph} {xs : List Nat} {x y : Nat} (unique : xs.Nodup)
    (live : y ∈ xs) (edge : adjacent g x y = true)
    (only : ∀ z ∈ xs,adjacent g x z = true → z = y) :
    (near g xs x).length = 1 ∧ pick g xs x = y := by
  have yListed : y ∈ near g xs x := List.mem_filter.mpr ⟨live,edge⟩
  have upper : (near g xs x).length ≤ [y].length :=
    (unique.filter _).length_le_of_subset (fun z mem => List.mem_singleton.mpr
      (only z (List.mem_filter.mp mem).1 (List.mem_filter.mp mem).2))
  have lower : [y].length ≤ (near g xs x).length :=
    (List.nodup_singleton y).length_le_of_subset (by intro z hz; simpa using (List.mem_singleton.mp hz).symm ▸ yListed)
  have eq : (near g xs x).length = 1 := Nat.le_antisymm upper lower
  cases find : xs.find? (adjacent g x) with
  | none => exact ((List.find?_eq_none.mp find y live) edge).elim
  | some z => exact ⟨eq,by simpa [pick,find] using only z (List.mem_of_find?_eq_some find) (List.find?_some find)⟩

private def LegRead (g : Graph) (m partner port : Site) (c : Hue) : Prop :=
  (near (wrapped g) (slots fixedStems) (siteName m)).length = 1 ∧
  (near (wrapped g) (middles (fixed g)) (siteName m)).length = 1 ∧
  (near (wrapped g) (terminals (fixed g)) (siteName m)).length = 1 ∧
  stemAt (fixed g) (siteName m) = siteName (Site.stem c) ∧
  mate (fixed g) (siteName m) = siteName partner ∧ terminal (fixed g) (siteName m) = siteName port

private theorem classified_leg {g : Graph} {m partner port : Site} {c : Hue}
    (stem : siteName (stem c) ∈ slots fixedStems)
    (inner : siteName partner ∈ middles (fixed g)) (outer : siteName port ∈ terminals (fixed g))
    (outside : siteName port ∉ middles (fixed g))
    (noInnerStem : siteName partner ∉ slots fixedStems) (noOuterStem : siteName port ∉ slots fixedStems)
    (neighbours : ∀ x : Site, adjacent (wrapped g) (siteName m) (siteName x) = true ↔
      x = port ∨ x = partner ∨ x = Site.stem c) : LegRead g m partner port c := by
  have stemsUnique : (slots fixedStems).Nodup := by decide
  have othersUnique : (others (fixed g)).Nodup := (List.nodup_dedup _).filter _
  have middleUnique : (middles (fixed g)).Nodup := othersUnique.filter _
  have terminalUnique : (terminals (fixed g)).Nodup := othersUnique.filter _
  obtain ⟨stemLen,stemPick⟩ := singleton_read stemsUnique stem ((neighbours _).mpr (.inr (.inr rfl))) (by
    intro z hz edge
    obtain ⟨d,rfl⟩ := in_stems.mp hz
    rcases (neighbours _).mp edge with eq | eq | eq
    · exact (noOuterStem (in_stems.mpr ⟨d,(congrArg siteName eq).symm⟩)).elim
    · exact (noInnerStem (in_stems.mpr ⟨d,(congrArg siteName eq).symm⟩)).elim
    · exact congrArg siteName eq)
  obtain ⟨midLen,midPick⟩ := singleton_read middleUnique inner ((neighbours _).mpr (.inr (.inl rfl))) (by
    intro z hz edge
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_others.mp (mem_middles.mp hz).1).1
    rcases (neighbours _).mp edge with rfl | rfl | rfl
    · exact (outside hz).elim
    · rfl
    · exact (no_stem_middle c hz).elim)
  obtain ⟨termLen,termPick⟩ := singleton_read terminalUnique outer ((neighbours _).mpr (.inl rfl)) (by
    intro z hz edge
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (mem_others.mp (mem_terminals.mp hz).1).1
    rcases (neighbours _).mp edge with rfl | rfl | rfl
    · rfl
    · exact (no_mid_terminal inner hz).elim
    · exact (no_stem_terminal c hz).elim)
  exact ⟨stemLen,midLen,termLen,stemPick,midPick,termPick⟩

private theorem r_read {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    LegRead g (middleR v i) (middleL v i) (left v) (last i) :=
  classified_leg (m := middleR v i) (in_stems.mpr ⟨last i,rfl⟩) (l_mid hv i) (is_terminal hv).1
    (mem_terminals.mp (is_terminal hv).1).2
    (by intro mem; obtain ⟨d,eq⟩ := in_stems.mp mem; exact Site.noConfusion (name_injective eq))
    (by intro mem; obtain ⟨d,eq⟩ := in_stems.mp mem; exact Site.noConfusion (name_injective eq))
    (fun _ => middleR_adj hv)

private theorem l_read {g : Graph} {v : Nat} (hv : v ∈ g.1) (i : Rule) :
    LegRead g (middleL v i) (middleR v i) (right v) (first i) :=
  classified_leg (m := middleL v i) (in_stems.mpr ⟨first i,rfl⟩) (r_mid hv i) (is_terminal hv).2
    (mem_terminals.mp (is_terminal hv).2).2
    (by intro mem; obtain ⟨d,eq⟩ := in_stems.mp mem; exact Site.noConfusion (name_injective eq))
    (by intro mem; obtain ⟨d,eq⟩ := in_stems.mp mem; exact Site.noConfusion (name_injective eq))
    (fun _ => middleL_adj hv)

private theorem wrapped_ready (g : Graph) : ready (fixed g) = true := by
  apply ready_exact.mpr
  refine ⟨wrapped_shell g,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,i,rfl | rfl⟩ := branch_mid_forms hx
    · obtain ⟨a,b,c,s,m,_⟩ := r_read hv i
      apply leg_exact.mpr
      refine ⟨a,b,c,?_⟩
      rw [s,m,(l_read hv i).2.2.2.1]
      exact fun bad => (rule_colours i).1 ((Site.stem.inj (name_injective bad)).symm)
    · obtain ⟨a,b,c,s,m,_⟩ := l_read hv i
      apply leg_exact.mpr
      refine ⟨a,b,c,?_⟩
      rw [s,m,(r_read hv i).2.2.2.1]
      exact fun bad => (rule_colours i).1 (Site.stem.inj (name_injective bad))
  · intro x hx
    apply bank_exact.mpr
    intro s hs t ht off
    obtain ⟨sc,rfl⟩ := in_stems.mp hs
    obtain ⟨tc,rfl⟩ := in_stems.mp ht
    have apart : sc ≠ tc := fun eq => off (congrArg (fun q => siteName (stem q)) eq)
    obtain ⟨v,hv,i,rfl | rfl⟩ := branch_mid_forms hx
    · obtain ⟨j,s,t⟩ := rule_complete sc tc apart
      obtain ⟨_,_,_,srj,mrj,trj⟩ := r_read hv j
      obtain ⟨_,_,_,_,mri,tri⟩ := r_read hv i
      obtain ⟨_,_,_,slj,_,tlj⟩ := l_read hv j
      have tli := (l_read hv i).2.2.2.2.2
      exact ⟨_,r_mid hv j,trj.trans tri.symm,by rw [mrj,mri,tlj,tli],by rw [mrj,slj,s],by rw [srj,t]⟩
    · obtain ⟨j,t,s⟩ := rule_complete tc sc apart.symm
      obtain ⟨_,_,_,slj,mlj,tlj⟩ := l_read hv j
      obtain ⟨_,_,_,_,mli,tli⟩ := l_read hv i
      obtain ⟨_,_,_,srj,_,trj⟩ := r_read hv j
      have tri := (r_read hv i).2.2.2.2.2
      exact ⟨_,l_mid hv j,tlj.trans tli.symm,by rw [mlj,mli,trj,tri],by rw [mlj,srj,s],by rw [slj,t]⟩

theorem try_condense_wrapped {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    tryCondense (wrapped g) = some (reduced (fixed g)) := by
  rw [tryCondense,assembled hv]
  simp [wrapped_ready]

open SignedPairs.PaletteQuotient (equalEdges unequalEdges classOf class_root class_visible root_eq_iff roots root)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxHeartbeats 260000

open Cslib.Logic.PL in
open Cslib.Complexity hiding Graph in
theorem threshold_condenses (f : CNF Nat) :
    ∃ out,tryCondense (CrownSideThreshold.thresholdInput f).1 = some out := by
  let g := WideRelativeCompletion.PairCompatibility.ObservedColour.compactAttack f
  have live : SAT.paletteVertex 0 ∈ g.1 := by
    change SAT.paletteVertex 0 ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2])
    exact List.mem_flatMap.mpr ⟨(SAT.paletteVertex 0,SAT.paletteVertex 1),List.mem_cons_self,List.mem_cons_self⟩
  exact ⟨_,try_condense_wrapped live⟩

private theorem cover_names (g : Graph) : (constraints (fixed g)).1 = terminals (fixed g) := rfl

private theorem graph_vertices (p : SignedPairs.Cover) :
    (SignedPairs.PaletteQuotient.graph p).1 = ((roots p).map Prod.snd).dedup := rfl

private theorem graph_edges (p : SignedPairs.Cover) :
    (SignedPairs.PaletteQuotient.graph p).2 =
      (unequalEdges p).map (fun e => (classOf (roots p) e.1,classOf (roots p) e.2)) := rfl

private theorem wrapped_edges (g : Graph) : (wrapped g).2 =
    (CrownSideThreshold.graphEdges g).map CrownSideThreshold.codeEdge := rfl

attribute [local irreducible] wrapped terminals middles terminal mate roots root classOf in
private theorem terminal_forms {g : Graph} {x : Nat} (ht : x ∈ terminals (fixed g)) :
    ∃ v ∈ g.1,x = siteName (left v) ∨ x = siteName (right v) := by

  obtain ⟨ho,hm⟩ := mem_terminals.mp ht
  obtain ⟨live,ha,hs⟩ := mem_others.mp ho
  rcases live_sites.mp live with ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨v,hv,rfl | rfl | ⟨i,rfl | rfl⟩⟩
  · exact (ha (in_anchors.mpr ⟨c,rfl⟩)).elim
  · exact (hs (in_stems.mpr ⟨c,rfl⟩)).elim
  · exact ⟨v,hv,.inl rfl⟩
  · exact ⟨v,hv,.inr rfl⟩
  · exact (hm (r_mid hv i)).elim
  · exact (hm (l_mid hv i)).elim

section
attribute [local irreducible] wrapped terminals middles terminal mate roots root classOf

private theorem equal_forms {g : Graph} {e : Edge} (used : e ∈ equalEdges (constraints (fixed g))) :
    ∃ v ∈ g.1, e = (siteName (left v),siteName (right v)) ∨ e = (siteName (right v),siteName (left v)) := by
  obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨opened,sign⟩ := List.mem_filter.mp listed
  rcases List.mem_append.mp (SignedPairs.open_link.mp opened).1 with link | other
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp link
    obtain ⟨v,hv,i,rfl | rfl⟩ := branch_mid_forms hx
    · obtain ⟨_,_,_,_,readMate,readTerm⟩ := r_read hv i
      exact ⟨v,hv,.inl (by simp only [SignedPairs.PaletteQuotient.pair,readMate,readTerm,(l_read hv i).2.2.2.2.2])⟩
    · obtain ⟨_,_,_,_,readMate,readTerm⟩ := l_read hv i
      exact ⟨v,hv,.inr (by simp only [SignedPairs.PaletteQuotient.pair,readMate,readTerm,(r_read hv i).2.2.2.2.2])⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp other
    exact (Bool.false_ne_true sign).elim

private theorem pair_link {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    (siteName (left v),siteName (right v)) ∈ equalEdges (constraints (fixed g)) := by
  refine List.mem_map.mpr ⟨(siteName (left v),siteName (right v),true),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
  refine SignedPairs.open_link.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨siteName (middleR v 0),r_mid hv 0,?_⟩),
    (is_terminal hv).1,(is_terminal hv).2⟩
  obtain ⟨_,_,_,_,readMate,readTerm⟩ := r_read hv 0
  simp only [readMate,readTerm,(l_read hv 0).2.2.2.2.2]

private theorem unequal_forms {g : Graph} {e : Edge} (scope : PairQuotient.ScopedEdges g) :
    e ∈ unequalEdges (constraints (fixed g)) ↔
      ∃ old ∈ g.2,e = (siteName (left old.1),siteName (right old.2)) := by
  constructor
  · intro edge
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp edge
    obtain ⟨opened,sign⟩ := List.mem_filter.mp listed
    obtain ⟨raw,a,b⟩ := SignedPairs.open_link.mp opened
    rcases List.mem_append.mp raw with link | other
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp link
      exact (Bool.false_ne_true sign).elim
    · obtain ⟨⟨u,v⟩,induced,rfl⟩ := List.mem_map.mp other
      change (u,v) ∈ ((wrapped g).2.filter (fun e : Edge =>
        (terminals (fixed g)).contains e.1 && (terminals (fixed g)).contains e.2)) at induced
      have part : (u,v) ∈ (wrapped g).2 := (List.mem_filter.mp induced).1
      rw [wrapped_edges] at part
      obtain ⟨⟨p,q⟩,used,eq⟩ := List.mem_map.mp part
      have names : siteName p = u ∧ siteName q = v := by simpa [CrownSideThreshold.codeEdge] using eq
      obtain ⟨rfl,rfl⟩ := names
      have noAnchor {s : Site} {c : Hue} (eq : s = anchor c) (h : siteName s ∈ terminals (fixed g)) : False :=
        (mem_others.mp (mem_terminals.mp h).1).2.1 (in_anchors.mpr ⟨c,congrArg siteName eq⟩)
      have noStem {s : Site} {c : Hue} (eq : s = stem c) (h : siteName s ∈ terminals (fixed g)) : False :=
        (mem_others.mp (mem_terminals.mp h).1).2.2 (in_stems.mpr ⟨c,congrArg siteName eq⟩)
      rcases CrownSideThreshold.edge_cases.mp used with basic | ⟨w,hw,i,pat⟩ | ⟨old,oldIn,same⟩
      · rcases List.mem_append.mp (CrownSideThreshold.shell_live basic).1 with anchorHere | stemHere
        · have typed := anchor_sites_iff.mp anchorHere
          cases p with
          | anchor c => exact (noAnchor (c := c) rfl a).elim
          | _ => exact typed.elim
        · have typed := stem_sites_iff.mp stemHere
          cases p with
          | stem c => exact (noStem (c := c) rfl a).elim
          | _ => exact typed.elim
      · simp only [CrownSideThreshold.pathEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pat
        rcases pat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (no_mid_terminal (r_mid hw i) b).elim
        · exact (no_mid_terminal (r_mid hw i) a).elim
        · exact (no_mid_terminal (l_mid hw i) a).elim
        · exact (no_mid_terminal (r_mid hw i) a).elim
        · exact (no_mid_terminal (l_mid hw i) a).elim
      · refine ⟨old,oldIn,?_⟩
        exact (congrArg CrownSideThreshold.codeEdge same).symm
  · rintro ⟨⟨u,v⟩,oldIn,rfl⟩
    obtain ⟨hu,hv⟩ := scope _ oldIn
    have a := (is_terminal hu).1
    have b := (is_terminal hv).2
    refine List.mem_map.mpr ⟨(siteName (left u),siteName (right v),false),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    refine SignedPairs.open_link.mpr
      ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(siteName (left u),siteName (right v)),?_,rfl⟩),a,b⟩
    change (siteName (left u),siteName (right v)) ∈ ((wrapped g).2.filter (fun e : Edge =>
      (terminals (fixed g)).contains e.1 && (terminals (fixed g)).contains e.2))
    have baseEdge : (left u,right v) ∈ CrownSideThreshold.graphEdges g :=
      CrownSideThreshold.edge_cases.mpr (.inr (.inr ⟨(u,v),oldIn,rfl⟩))
    refine List.mem_filter.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩⟩
    rw [wrapped_edges]
    exact List.mem_map.mpr ⟨_,baseEdge,rfl⟩

private def sourceLabel (g : Graph) (v : Nat) : Nat :=
  classOf (roots (constraints (fixed g))) (siteName (left v))

private theorem right_label {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    classOf (roots (constraints (fixed g))) (siteName (right v)) = sourceLabel g v := by
  have a : siteName (left v) ∈ (constraints (fixed g)).1 := (is_terminal hv).1
  have b : siteName (right v) ∈ (constraints (fixed g)).1 := (is_terminal hv).2
  have connected := (root_eq_iff (equalEdges (constraints (fixed g))) b a).mpr (.single (.inr (pair_link hv)))
  exact (class_root b).trans (connected.trans (class_root a).symm)

private theorem labels_injective {g : Graph} {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1)
    (same : sourceLabel g u = sourceLabel g v) : u = v := by
  have a : siteName (left u) ∈ (constraints (fixed g)).1 := (is_terminal hu).1
  have b : siteName (left v) ∈ (constraints (fixed g)).1 := (is_terminal hv).1
  have reaches := (root_eq_iff (equalEdges (constraints (fixed g))) a b).mp
    ((class_root a).symm.trans (same.trans (class_root b)))
  have owner {x y : Nat} (linked : (x,y) ∈ equalEdges (constraints (fixed g))) :
      x.unpair.2 = y.unpair.2 := by
    obtain ⟨w,_,eq | eq⟩ := equal_forms linked
    all_goals simp [Prod.mk.injEq,CrownSideThreshold.name] at eq; rcases eq with ⟨rfl,rfl⟩; simp
  simpa [CrownSideThreshold.name] using
    (Merge.walk_eq (fun x => x.unpair.2) (fun x y arc => arc.elim owner (fun h => (owner h).symm)) reaches)

private theorem output_labels {g : Graph} {x : Nat} :
    x ∈ (reduced (fixed g)).1 ↔ ∃ v ∈ g.1,x = sourceLabel g v := by
  constructor
  · intro live
    change x ∈ (SignedPairs.PaletteQuotient.graph (constraints (fixed g))).1 at live
    rw [graph_vertices] at live
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_dedup.mp live)
    rw [roots] at he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have xLabel : x = classOf (roots (constraints (fixed g))) z := eq.symm.trans (class_root hz).symm
    obtain ⟨v,hv,rfl | rfl⟩ := terminal_forms ((cover_names g) ▸ hz)
    · exact ⟨v,hv,xLabel⟩
    · exact ⟨v,hv,xLabel.trans (right_label hv)⟩
  · rintro ⟨v,hv,rfl⟩
    exact class_visible (show siteName (left v) ∈ (constraints (fixed g)).1 from (is_terminal hv).1)

theorem condense_recovers_source {g out : Graph} (scope : PairQuotient.ScopedEdges g)
    {v : Nat} (hv : v ∈ g.1) (hit : tryCondense (wrapped g) = some out) :
    ∃ label : Nat → Nat,
      (∀ a ∈ g.1,∀ b ∈ g.1,label a = label b → a = b) ∧
      (∀ x,x ∈ out.1 ↔ ∃ a ∈ g.1,x = label a) ∧
      (∀ e,e ∈ out.2 ↔ ∃ old ∈ g.2,e = (label old.1,label old.2)) := by
  have same := Option.some.inj ((try_condense_wrapped hv).symm.trans hit)
  subst out
  refine ⟨sourceLabel g,(fun a ha b hb => labels_injective ha hb),(fun _ => output_labels),?_⟩
  intro e
  change e ∈ (SignedPairs.PaletteQuotient.graph (constraints (fixed g))).2 ↔ _
  rw [graph_edges]
  constructor
  · intro linked
    obtain ⟨before,beforeIn,rfl⟩ := List.mem_map.mp linked
    obtain ⟨⟨u,v⟩,oldIn,rfl⟩ := (unequal_forms scope).mp beforeIn
    refine ⟨(u,v),oldIn,?_⟩
    exact Prod.ext rfl (right_label (scope _ oldIn).2)
  · rintro ⟨⟨u,v⟩,oldIn,rfl⟩
    refine List.mem_map.mpr ⟨(siteName (left u),siteName (right v)),(unequal_forms scope).mpr ⟨(u,v),oldIn,rfl⟩,?_⟩
    exact Prod.ext rfl (right_label (scope _ oldIn).2)

end

end CanonicalResidual.ColourApexFold.PalettePaths
