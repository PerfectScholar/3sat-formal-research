import ResidualColourCrownSideRepairNative

/-! At the non-strict one-third threshold, a bipartite interior can encode arbitrary 3-colouring. -/
namespace CanonicalResidual.ColourApexFold.CrownSideThreshold

abbrev Hue := Fin 3
abbrev Rule := Fin 6

def first (i : Rule) : Hue := [0,0,1,1,2,2][i.val]'i.isLt
def last (i : Rule) : Hue := [1,2,0,2,0,1][i.val]'i.isLt
def spare (i : Rule) : Hue := [2,1,2,0,1,0][i.val]'i.isLt

theorem rule_colours (i : Rule) : first i ≠ last i ∧ first i ≠ spare i ∧ last i ≠ spare i := by
  fin_cases i <;> decide

theorem rule_complete (a b : Hue) (apart : a ≠ b) : ∃ i,first i = a ∧ last i = b := by
  fin_cases a <;> fin_cases b <;> first | exact (apart rfl).elim | decide

/-- With lists `{a,c}` and `{b,c}` at its middle sites, a three-edge path excludes precisely `(a,b)`. -/
theorem path_excludes_pair {a b c x y : Hue} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ p q : Hue,p ≠ b ∧ q ≠ a ∧ x ≠ p ∧ p ≠ q ∧ q ≠ y) ↔ ¬(x = a ∧ y = b) := by
  have all : ∀ a b c x y : Hue,a ≠ b → a ≠ c → b ≠ c →
    ((∃ p q : Hue,p ≠ b ∧ q ≠ a ∧ x ≠ p ∧ p ≠ q ∧ q ≠ y) ↔ ¬(x = a ∧ y = b)) := by decide +kernel
  exact all a b c x y ab ac bc

inductive Site where
  | anchor (c : Hue)
  | stem (c : Hue)
  | left (v : Nat)
  | right (v : Nat)
  | middleR (v : Nat) (i : Rule)
  | middleL (v : Nat) (i : Rule)
  deriving DecidableEq

open Site

abbrev SiteEdge := Site × Site

def name : Site → Nat
  | anchor c => Nat.pair 0 c.val
  | stem c => Nat.pair 1 c.val
  | left v => Nat.pair 2 v
  | right v => Nat.pair 3 v
  | middleR v i => Nat.pair 4 (Nat.pair v i.val)
  | middleL v i => Nat.pair 5 (Nat.pair v i.val)

theorem name_injective : Function.Injective name := by
  intro x y eq
  cases x <;> cases y <;> simp_all [name,Nat.pair_eq_pair,Fin.ext_iff]

def codeEdge (e : SiteEdge) : Edge := (name e.1,name e.2)

def anchorSites : List Site := [anchor 0,anchor 1,anchor 2]
def stemSites : List Site := [stem 0,stem 1,stem 2]

def shell : List SiteEdge :=
  [(anchor 0,anchor 1),(anchor 0,anchor 2),(anchor 1,anchor 2),
   (stem 0,anchor 1),(stem 0,anchor 2),(stem 1,anchor 0),(stem 1,anchor 2),(stem 2,anchor 0),(stem 2,anchor 1)]

def cellSites (v : Nat) : List Site := left v :: right v ::
  (List.finRange 6).flatMap (fun i => [middleR v i,middleL v i])

def pathEdges (v : Nat) (i : Rule) : List SiteEdge :=
  [(left v,middleR v i),(middleR v i,middleL v i),(middleL v i,right v),
   (middleR v i,stem (last i)),(middleL v i,stem (first i))]

def cellEdges (v : Nat) : List SiteEdge := (List.finRange 6).flatMap (pathEdges v)

def crossEdge (e : Edge) : SiteEdge := (left e.1,right e.2)

def interiorSites (g : Graph) : List Site := g.1.flatMap cellSites
def graphSites (g : Graph) : List Site := anchorSites ++ stemSites ++ interiorSites g
def graphEdges (g : Graph) : List SiteEdge := shell ++ g.1.flatMap cellEdges ++ g.2.map crossEdge

def wrapped (g : Graph) : Graph := ((graphSites g).map name,(graphEdges g).map codeEdge)
def region (g : Graph) : List Nat := (stemSites ++ interiorSites g).map name

def IsAnchor : Site → Prop
  | anchor _ => True
  | _ => False

def IsStem : Site → Prop
  | stem _ => True
  | _ => False

theorem anchor_sites_iff {x : Site} : x ∈ anchorSites ↔ IsAnchor x := by
  cases x <;> simp [anchorSites,IsAnchor]
  next c => fin_cases c <;> decide

theorem stem_sites_iff {x : Site} : x ∈ stemSites ↔ IsStem x := by
  cases x <;> simp [stemSites,IsStem]
  next c => fin_cases c <;> decide

theorem cell_site_cases {v : Nat} {x : Site} : x ∈ cellSites v ↔
    x = left v ∨ x = right v ∨ ∃ i : Rule,x = middleR v i ∨ x = middleL v i := by
  simp only [cellSites,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.not_mem_nil,or_false]

theorem interior_site_cases {g : Graph} {x : Site} : x ∈ interiorSites g ↔
    ∃ v ∈ g.1,x = left v ∨ x = right v ∨ ∃ i : Rule,x = middleR v i ∨ x = middleL v i := by
  simp only [interiorSites,List.mem_flatMap,cell_site_cases]

theorem edge_cases {g : Graph} {e : SiteEdge} : e ∈ graphEdges g ↔
    e ∈ shell ∨ (∃ v ∈ g.1,∃ i : Rule,e ∈ pathEdges v i) ∨ (∃ uv ∈ g.2,crossEdge uv = e) := by
  simp only [graphEdges,List.mem_append,List.mem_flatMap,cellEdges,List.mem_map,List.mem_finRange,
    true_and,or_assoc]

theorem shell_anchor_ne {a b : Hue} (apart : a ≠ b) : (anchor a,anchor b) ∈ shell ∨ (anchor b,anchor a) ∈ shell := by
  fin_cases a <;> fin_cases b <;> first | exact (apart rfl).elim | decide

theorem shell_stem_anchor {a b : Hue} : (stem a,anchor b) ∈ shell ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem shell_live {e : SiteEdge} (used : e ∈ shell) :
    e.1 ∈ anchorSites ++ stemSites ∧ e.2 ∈ anchorSites ++ stemSites := by
  simp only [shell,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cell_edge_live {g : Graph} {v : Nat} (live : v ∈ g.1) {i : Rule} {e : SiteEdge}
    (used : e ∈ pathEdges v i) : e.1 ∈ graphSites g ∧ e.2 ∈ graphSites g := by
  have inCell {s : Site} (h : s ∈ cellSites v) : s ∈ graphSites g :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,live,h⟩)
  have fixedStem (c : Hue) : stem c ∈ graphSites g :=
    List.mem_append_left _ (List.mem_append_right _ (stem_sites_iff.mpr trivial))
  have l := inCell (cell_site_cases.mpr (.inl rfl))
  have r := inCell (cell_site_cases.mpr (.inr (.inl rfl)))
  have p := inCell (cell_site_cases.mpr (.inr (.inr ⟨i,.inl rfl⟩)))
  have q := inCell (cell_site_cases.mpr (.inr (.inr ⟨i,.inr rfl⟩)))
  simp only [pathEdges,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · exact ⟨l,p⟩
  · exact ⟨p,q⟩
  · exact ⟨q,r⟩
  · exact ⟨p,fixedStem _⟩
  · exact ⟨q,fixedStem _⟩

theorem graph_edge_live {g : Graph} (scope : PairQuotient.ScopedEdges g) {e : SiteEdge}
    (used : e ∈ graphEdges g) : e.1 ∈ graphSites g ∧ e.2 ∈ graphSites g := by
  rcases edge_cases.mp used with fixed | ⟨v,hv,i,part⟩ | ⟨uv,hinge,rfl⟩
  · exact ⟨List.mem_append_left _ (shell_live fixed).1,List.mem_append_left _ (shell_live fixed).2⟩
  · exact cell_edge_live hv part
  · obtain ⟨u,v⟩ := scope uv hinge
    exact ⟨List.mem_append_right _ (interior_site_cases.mpr ⟨uv.1,u,.inl rfl⟩),
      List.mem_append_right _ (interior_site_cases.mpr ⟨uv.2,v,.inr (.inl rfl)⟩)⟩

theorem wrapped_scope {g : Graph} (scope : PairQuotient.ScopedEdges g) : PairQuotient.ScopedEdges (wrapped g) := by
  intro e he
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp he
  exact ⟨List.mem_map_of_mem (graph_edge_live scope used).1,List.mem_map_of_mem (graph_edge_live scope used).2⟩

def EdgePaint (g : Graph) (paint : Site → Hue) : Prop :=
  ∀ e ∈ graphEdges g,paint e.1 ≠ paint e.2

theorem proper_from_edges {g : Graph} {paint : Nat → Hue}
    (checks : EdgePaint g (paint ∘ name)) : Proper (wrapped g) paint := by
  intro x _ y _ link
  have forward {u v : Nat} (used : (u,v) ∈ (wrapped g).2) : paint u ≠ paint v := by
    obtain ⟨old,found,same⟩ := List.mem_map.mp used
    have ⟨firstEq,secondEq⟩ := Prod.mk.inj same
    change name old.1 = u at firstEq
    change name old.2 = v at secondEq
    rw [← firstEq,← secondEq]
    exact checks old found
  exact (adjacent_iff.mp link).elim forward (fun back => (forward back).symm)

theorem edges_from_proper {g : Graph} {paint : Nat → Hue} (scope : PairQuotient.ScopedEdges g)
    (proper : Proper (wrapped g) paint) : EdgePaint g (paint ∘ name) := by
  intro e he
  obtain ⟨left,right⟩ := graph_edge_live scope he
  exact proper _ (List.mem_map_of_mem left) _ (List.mem_map_of_mem right)
    (adjacent_iff.mpr (.inl (List.mem_map_of_mem he)))

theorem shell_forces_stem {g : Graph} {paint : Site → Hue} (proper : EdgePaint g paint) (c : Hue) :
    paint (stem c) = paint (anchor c) := by
  have fresh (a b : Hue) (ne : a ≠ b) : paint (anchor a) ≠ paint (anchor b) := by
    exact (shell_anchor_ne ne).elim (fun h => proper _ (edge_cases.mpr (.inl h)))
      (fun h => (proper _ (edge_cases.mpr (.inl h))).symm)
  have injective : Function.Injective (paint ∘ anchor) := by
    intro a b same
    by_contra apart
    exact fresh a b apart same
  have onto := Finite.injective_iff_surjective.mp injective
  obtain ⟨b,hb⟩ := onto (paint (stem c))
  by_cases same : c = b
  · simpa [Function.comp_apply,same] using hb.symm
  · exact (proper _ (edge_cases.mpr (.inl (shell_stem_anchor.mpr same))) hb.symm).elim

theorem paths_force_equality {g : Graph} {paint : Site → Hue} (proper : EdgePaint g paint)
    {v : Nat} (live : v ∈ g.1) : paint (left v) = paint (right v) := by
  have distinct (a b : Hue) (ne : a ≠ b) : paint (anchor a) ≠ paint (anchor b) :=
    (shell_anchor_ne ne).elim (fun h => proper _ (edge_cases.mpr (.inl h)))
      (fun h => (proper _ (edge_cases.mpr (.inl h))).symm)
  have onto : Function.Surjective (paint ∘ anchor) := Finite.injective_iff_surjective.mp (fun {a b} same => by
    by_contra ne
    exact distinct a b ne same)
  obtain ⟨a,ha⟩ := onto (paint (left v))
  obtain ⟨b,hb⟩ := onto (paint (right v))
  by_cases eq : a = b
  · exact ha.symm.trans (eq ▸ hb)
  obtain ⟨i,ai,bi⟩ := rule_complete a b eq
  have use {e : SiteEdge} (inPath : e ∈ pathEdges v i) : paint e.1 ≠ paint e.2 :=
    proper e (edge_cases.mpr (.inr (.inl ⟨v,live,i,inPath⟩)))
  have apart := rule_colours i
  let pa := paint (anchor (first i))
  let pb := paint (anchor (last i))
  have forbid := (path_excludes_pair (x := paint (left v)) (y := paint (right v))
    (distinct _ _ apart.1) (distinct _ _ apart.2.1) (distinct _ _ apart.2.2)).mp
  have leftLink : paint (left v) ≠ paint (middleR v i) := use (e := (left v,middleR v i)) (by simp [pathEdges])
  have midLink : paint (middleR v i) ≠ paint (middleL v i) := use (e := (middleR v i,middleL v i)) (by simp [pathEdges])
  have rightLink : paint (middleL v i) ≠ paint (right v) := use (e := (middleL v i,right v)) (by simp [pathEdges])
  have rp : paint (middleR v i) ≠ pb := by
    rw [show pb = paint (stem (last i)) from (shell_forces_stem proper _).symm]
    exact use (e := (middleR v i,stem (last i))) (by simp [pathEdges])
  have lp : paint (middleL v i) ≠ pa := by
    rw [show pa = paint (stem (first i)) from (shell_forces_stem proper _).symm]
    exact use (e := (middleL v i,stem (first i))) (by simp [pathEdges])
  exact (forbid ⟨_,_,rp,lp,leftLink,midLink,rightLink⟩
    ⟨by simpa [pa,ai,Function.comp_apply] using ha.symm,by simpa [pb,bi,Function.comp_apply] using hb.symm⟩).elim

private def pathLeftColour (i : Rule) (x : Hue) : Hue := if x = first i then spare i else first i
private def pathRightColour (i : Rule) (x : Hue) : Hue := if x = first i then last i else if x = last i then spare i else last i

private theorem fill_path (i : Rule) (x : Hue) :
    let p := pathLeftColour i x
    let q := pathRightColour i x
    p ≠ last i ∧ q ≠ first i ∧ x ≠ p ∧ p ≠ q ∧ q ≠ x := by
  fin_cases i <;> fin_cases x <;> decide

private def copyPaint (paint : Nat → Hue) : Site → Hue
  | anchor c | stem c => c
  | left v | right v => paint v
  | middleR v i => pathLeftColour i (paint v)
  | middleL v i => pathRightColour i (paint v)

private theorem paint_shell (paint : Nat → Hue) {e : SiteEdge} (used : e ∈ shell) :
    copyPaint paint e.1 ≠ copyPaint paint e.2 := by
  simp only [shell,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [copyPaint]

private theorem paint_path (paint : Nat → Hue) {v : Nat} {i : Rule} {e : SiteEdge}
    (part : e ∈ pathEdges v i) : copyPaint paint e.1 ≠ copyPaint paint e.2 := by
  have fits := fill_path i (paint v)
  simp only [pathEdges,List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl | rfl | rfl | rfl
  · exact fits.2.2.1
  · exact fits.2.2.2.1
  · exact fits.2.2.2.2
  · exact fits.1
  · exact fits.2.1

private theorem copy_paints_edges {g : Graph} {paint : Nat → Hue} (proper : Proper g paint)
    (scope : PairQuotient.ScopedEdges g) : EdgePaint g (copyPaint paint) := by
  intro e used
  rcases edge_cases.mp used with fixed | ⟨v,hv,i,part⟩ | ⟨uv,hinge,rfl⟩
  · exact paint_shell paint fixed
  · exact paint_path paint part
  · obtain ⟨left,right⟩ := scope uv hinge
    exact proper _ left _ right (adjacent_iff.mpr (.inl hinge))

def FixesAnchors (paint : Nat → Hue) : Prop := ∀ c : Hue,paint (name (anchor c)) = c

private theorem extend_with_fixed_anchors {g : Graph} {paint : Nat → Hue} (proper : Proper g paint)
    (scope : PairQuotient.ScopedEdges g) : ∃ full : Nat → Hue,Proper (wrapped g) full ∧ FixesAnchors full := by
  classical
  let full := Function.extend name (copyPaint paint) (fun _ => 0)
  have same : full ∘ name = copyPaint paint := Function.extend_comp name_injective _ _
  refine ⟨full,proper_from_edges ?_,fun c => congrFun same (anchor c)⟩
  rw [same]
  exact copy_paints_edges proper scope

theorem wrapped_exact {g : Graph} (scope : PairQuotient.ScopedEdges g) : Colourable (wrapped g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    have coloured := edges_from_proper scope proper
    refine ⟨fun v => paint (name (left v)),?_⟩
    have directed {x y : Nat} (edge : (x,y) ∈ g.2) : paint (name (left x)) ≠ paint (name (left y)) := by
      have distinct := coloured (crossEdge (x,y)) (edge_cases.mpr (.inr (.inr ⟨_,edge,rfl⟩)))
      have same := paths_force_equality coloured (scope (x,y) edge).2
      exact fun bad => distinct (bad.trans same)
    intro u _ v _ edge
    exact (adjacent_iff.mp edge).elim directed (fun back => (directed back).symm)
  · rintro ⟨paint,proper⟩
    obtain ⟨full,proper',_⟩ := extend_with_fixed_anchors proper scope
    exact ⟨full,proper'⟩

theorem fixed_anchors_exact {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    (∃ paint : Nat → Hue,Proper (wrapped g) paint ∧ FixesAnchors paint) ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper,_⟩
    exact (wrapped_exact scope).mp ⟨paint,proper⟩
  · rintro ⟨paint,proper⟩
    exact extend_with_fixed_anchors proper scope

open CrownSideRepair (boundary stems interior erase misses mem_boundary mem_stems mem_interior
  stems_nodup mem_misses erase_adjacent)

theorem adjacent_sites {g : Graph} {x y : Site} : adjacent (wrapped g) (name x) (name y) = true ↔
    (x,y) ∈ graphEdges g ∨ (y,x) ∈ graphEdges g := by
  have directed (a b : Site) : (name a,name b) ∈ (wrapped g).2 ↔ (a,b) ∈ graphEdges g := by
    change codeEdge (a,b) ∈ (graphEdges g).map codeEdge ↔ (a,b) ∈ graphEdges g
    exact List.mem_map_of_injective (fun e f same => Prod.ext
      (name_injective (congrArg Prod.fst same)) (name_injective (congrArg Prod.snd same)))
  rw [adjacent_iff,directed,directed]

private theorem interior_site_types {g : Graph} {x : Site} (hx : x ∈ interiorSites g) :
    ¬ IsAnchor x ∧ ¬ IsStem x := by
  obtain ⟨v,_,h | h | ⟨i,h | h⟩⟩ := interior_site_cases.mp hx <;> rw [h] <;> simp [IsAnchor,IsStem]

private theorem region_list_forms {g : Graph} {x : Site} : name x ∈ region g ↔
    IsStem x ∨ x ∈ interiorSites g := by
  change _ ∈ (stemSites ++ interiorSites g).map name ↔ _
  rw [List.mem_map_of_injective name_injective,List.mem_append,stem_sites_iff]

private theorem region_not_anchor {g : Graph} {x : Site} (inR : name x ∈ region g) : ¬ IsAnchor x := by
  rcases region_list_forms.mp inR with hs | h
  · cases x <;> simp_all [IsAnchor,IsStem]
  · exact (interior_site_types h).1

private theorem to_anchor {g : Graph} {x : Site} {b : Hue} (hx : ¬ IsAnchor x) :
    adjacent (wrapped g) (name x) (name (anchor b)) = true ↔ ∃ a : Hue,x = stem a ∧ a ≠ b := by
  constructor
  · rw [adjacent_sites]
    rintro (out | in_)
    · rcases edge_cases.mp out with fixed | ⟨v,_,i,inPath⟩ | ⟨⟨u,v⟩,_,eq⟩
      · have xShell := List.mem_append.mp (shell_live fixed).1
        rcases xShell with anchor_ | stem_
        · exact (hx (anchor_sites_iff.mp anchor_)).elim
        · have hs := stem_sites_iff.mp stem_
          cases x with
          | stem a => exact ⟨a,rfl,shell_stem_anchor.mp fixed⟩
          | _ => exact hs.elim
      · simp [pathEdges] at inPath
      · simp [crossEdge] at eq
    · rcases edge_cases.mp in_ with fixed | ⟨v,_,i,inPath⟩ | ⟨⟨u,v⟩,_,eq⟩
      · simp only [shell,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at fixed
        rcases fixed with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | bad | bad | bad | bad | bad | bad
        all_goals first | exact (hx trivial).elim | cases bad.1
      · simp [pathEdges] at inPath
      · simp [crossEdge] at eq
  · rintro ⟨a,rfl,apart⟩
    exact adjacent_sites.mpr (.inl (edge_cases.mpr (.inl (shell_stem_anchor.mpr apart))))

theorem boundary_is_anchors {g : Graph} {x : Nat} : x ∈ boundary (wrapped g) (region g) ↔
    ∃ c : Hue,x = name (anchor c) := by
  constructor
  · intro found
    obtain ⟨live,out,_,_,_⟩ := mem_boundary.mp found
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp live
    rcases List.mem_append.mp hs with scheduled | locals
    · rcases List.mem_append.mp scheduled with anchors | fixedStems
      · cases s with
        | anchor c => exact ⟨c,rfl⟩
        | _ => exact (anchor_sites_iff.mp anchors).elim
      · exact (out (region_list_forms.mpr (.inl (stem_sites_iff.mp fixedStems)))).elim
    · exact (out (region_list_forms.mpr (.inr locals))).elim
  · rintro ⟨c,rfl⟩
    obtain ⟨a,off⟩ : ∃ a : Hue,a ≠ c := by fin_cases c <;> decide
    have near : name (stem a) ∈ region g := region_list_forms.mpr (.inl trivial)
    have live : name (anchor c) ∈ (wrapped g).1 := List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_left _ (anchor_sites_iff.mpr trivial)))
    refine mem_boundary.mpr ⟨live,fun bad => region_not_anchor bad trivial,name (stem a),near,?_⟩
    exact (adjacent_symm ..).trans ((to_anchor (g := g) (x := stem a) (fun h => h)).mpr ⟨a,rfl,off⟩)

theorem stems_are_three {g : Graph} {x : Nat} : x ∈ stems (wrapped g) (region g) ↔
    ∃ c : Hue,x = name (stem c) := by
  constructor
  · intro hit
    obtain ⟨inside,y,onBoundary,edge⟩ := mem_stems.mp hit
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp inside
    obtain ⟨b,rfl⟩ := boundary_is_anchors.mp onBoundary
    obtain ⟨a,rfl,_⟩ := (to_anchor (region_not_anchor inside)).mp edge
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,off⟩ : ∃ b : Hue,a ≠ b := by fin_cases a <;> decide
    refine mem_stems.mpr ⟨region_list_forms.mpr (.inl trivial),name (anchor b),boundary_is_anchors.mpr ⟨b,rfl⟩,?_⟩
    exact (to_anchor (x := stem a) (fun h => h)).mpr ⟨a,rfl,off⟩

theorem interior_sites_exact {g : Graph} {x : Site} : name x ∈ interior (wrapped g) (region g) ↔
    x ∈ interiorSites g := by
  rw [mem_interior,region_list_forms]
  constructor
  · rintro ⟨hs | local_,outside⟩
    · cases x with
      | stem c => exact (outside (stems_are_three.mpr ⟨c,rfl⟩)).elim
      | _ => exact hs.elim
    · exact local_
  · intro local_
    refine ⟨.inr local_,?_⟩
    intro forbidden
    obtain ⟨a,same⟩ := stems_are_three.mp forbidden
    have eq := name_injective same
    exact (interior_site_types local_).2 (eq ▸ trivial)

theorem independent_stems (g : Graph) :
    ∀ x ∈ stems (wrapped g) (region g),∀ y ∈ stems (wrapped g) (region g),adjacent (wrapped g) x y = false := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := stems_are_three.mp hx
  obtain ⟨b,rfl⟩ := stems_are_three.mp hy
  have absent (u v : Hue) : (stem u,stem v) ∉ graphEdges g := by
    intro bad
    rcases edge_cases.mp bad with fixed | ⟨w,_,i,part⟩ | ⟨⟨w,z⟩,_,eq⟩
    · simp [shell] at fixed
    · simp [pathEdges] at part
    · simp [crossEdge] at eq
  exact Bool.eq_false_iff.mpr (fun bad => (adjacent_sites.mp bad).elim (absent a b) (absent b a))

theorem boundary_count (g : Graph) : (boundary (wrapped g) (region g)).length = 3 := by
  let keep (x : Nat) := !(region g).contains x && (region g).any (adjacent (wrapped g) x)
  let outside := anchorSites.map name
  have covered (s : Nat) (hs : s ∈ outside) : keep s = true := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    have isAnchor := anchor_sites_iff.mp hx
    cases x with
    | anchor c => exact (List.mem_filter.mp (boundary_is_anchors.mpr ⟨c,rfl⟩)).2
    | _ => exact isAnchor.elim
  have reject (s : Nat) (hs : s ∈ region g) : keep s ≠ true := by
    have : (region g).contains s = true := List.contains_iff_mem.mpr hs
    simp only [keep,this,Bool.not_true,Bool.false_and]
    exact Bool.false_ne_true
  have source : (wrapped g).1 = outside ++ region g := by
    simp [wrapped,graphSites,outside,region,List.map_append,List.append_assoc]
  change ((wrapped g).1.filter keep).length = 3
  rw [source,List.filter_append,List.filter_eq_self.mpr covered,List.filter_eq_nil_iff.mpr reject,List.append_nil]
  rfl

theorem stems_count (g : Graph) : (stems (wrapped g) (region g)).length = 3 := by
  let ss := stems (wrapped g) (region g)
  let fixed := stemSites.map name
  have same (s : Nat) : s ∈ ss ↔ s ∈ fixed := by
    rw [stems_are_three]
    constructor
    · rintro ⟨c,rfl⟩
      exact List.mem_map_of_mem (stem_sites_iff.mpr trivial)
    · intro h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have hs := stem_sites_iff.mp hv
      cases v with
      | stem c => exact ⟨c,rfl⟩
      | _ => exact hs.elim
  have proper := stems_nodup (wrapped g) (region g)
  have fixedUnique : fixed.Nodup := by decide
  exact Nat.le_antisymm (proper.length_le_of_subset (fun s h => (same s).mp h))
    (fixedUnique.length_le_of_subset (fun s h => (same s).mpr h))

theorem exact_one_third {g : Graph} {x : Nat} (atBoundary : x ∈ boundary (wrapped g) (region g)) :
    3 * (misses (wrapped g) (stems (wrapped g) (region g)) x).length =
      (stems (wrapped g) (region g)).length := by
  obtain ⟨b,rfl⟩ := boundary_is_anchors.mp atBoundary
  let ss := stems (wrapped g) (region g)
  have proper := stems_nodup (wrapped g) (region g)
  have mass : ss.length = 3 := stems_count g
  have absent (a : Hue) : adjacent (wrapped g) (name (anchor b)) (name (stem a)) = false ↔ a = b := by
    rw [adjacent_symm,Bool.eq_false_iff,ne_eq,to_anchor (x := stem a) (fun h => h)]
    simp only [Site.stem.injEq,exists_eq_left',not_ne_iff]
  let ms := misses (wrapped g) ss (name (anchor b))
  have which (s : Nat) : s ∈ ms ↔ s ∈ [name (stem b)] := by
    rw [mem_misses]
    constructor
    · rintro ⟨uses,no⟩
      obtain ⟨a,rfl⟩ := stems_are_three.mp uses
      exact List.mem_singleton.mpr (congrArg (name ∘ stem) ((absent a).mp no))
    · intro lone
      rw [List.mem_singleton.mp lone]
      exact ⟨stems_are_three.mpr ⟨b,rfl⟩,(absent b).mpr rfl⟩
  have single : ms.length = 1 := Nat.le_antisymm ((proper.filter _).length_le_of_subset (fun s h => (which s).mp h))
    ((List.nodup_singleton _).length_le_of_subset (fun s h => (which s).mpr h))
  change 3 * ms.length = ss.length
  rw [single,mass]

def part : Site → Bool
  | left _ | middleL _ _ => false
  | _ => true

theorem interior_bipartite (g : Graph) :
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Bipartite
      (induce (wrapped g) (interior (wrapped g) (region g))).2 := by
  classical
  let cut := Function.extend name part (fun _ => false)
  have cutAt (s : Site) : cut (name s) = part s := name_injective.extend_apply _ _ _
  refine ⟨cut,?_⟩
  intro e used
  have both := OnePortPeel.induced_scope (wrapped g) (interior (wrapped g) (region g)) e used
  obtain ⟨uv,old,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  change cut (name uv.1) ≠ cut (name uv.2)
  rw [cutAt,cutAt]
  have x := interior_site_types (interior_sites_exact.mp both.1)
  have y := interior_site_types (interior_sites_exact.mp both.2)
  rcases edge_cases.mp old with fixed | ⟨v,_,i,found⟩ | ⟨⟨u,v⟩,_,rfl⟩
  · exact False.elim ((List.mem_append.mp (shell_live fixed).1).elim
      (fun h => x.1 (anchor_sites_iff.mp h)) (fun h => x.2 (stem_sites_iff.mp h)))
  · simp only [pathEdges,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl
    · exact Bool.false_ne_true
    · exact (by decide : true ≠ false)
    · exact Bool.false_ne_true
    · exact (y.2 trivial).elim
    · exact (y.2 trivial).elim
  · exact Bool.false_ne_true

theorem region_live (g : Graph) : region g ⊆ (wrapped g).1 := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hs with fixed | local_
  · exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ fixed))
  · exact List.mem_map_of_mem (List.mem_append_right _ local_)

theorem relaxed_fixed_anchors {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    ∃ paint : Nat → Hue,Proper (erase (wrapped g) (interior (wrapped g) (region g))) paint ∧ FixesAnchors paint := by
  classical
  let paint := Function.extend name (copyPaint fun _ => 0) (fun _ => 0)
  have colourAt (s : Site) : paint (name s) = copyPaint (fun _ => 0) s := name_injective.extend_apply _ _ _
  have forward {a b : Nat} (e : (a,b) ∈ (wrapped g).2)
      (kept : ¬(a ∈ interior (wrapped g) (region g) ∧ b ∈ interior (wrapped g) (region g))) :
      paint a ≠ paint b := by
    obtain ⟨uv,found,eq⟩ := List.mem_map.mp e
    obtain ⟨firstEq,secondEq⟩ := Prod.mk.inj eq
    change name uv.1 = a at firstEq
    change name uv.2 = b at secondEq
    rw [← firstEq,← secondEq,colourAt,colourAt]
    rcases edge_cases.mp found with fixed | ⟨v,_,i,part⟩ | ⟨⟨u,v⟩,used,rfl⟩
    · exact paint_shell _ fixed
    · exact paint_path _ part
    · obtain ⟨lu,lv⟩ := scope _ used
      exact (kept ⟨firstEq ▸ (interior_sites_exact.mpr (interior_site_cases.mpr ⟨u,lu,.inl rfl⟩)),
        secondEq ▸ (interior_sites_exact.mpr (interior_site_cases.mpr ⟨v,lv,.inr (.inl rfl)⟩))⟩).elim
  refine ⟨paint,?_,fun c => colourAt (anchor c)⟩
  intro a _ b _ edge
  obtain ⟨old,kept⟩ := erase_adjacent.mp edge
  exact (adjacent_iff.mp old).elim (fun e => forward e kept) (fun e => (forward e (fun both => kept both.symm)).symm)

theorem relaxed_colourable {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    Colourable (erase (wrapped g) (interior (wrapped g) (region g))) 3 := by
  obtain ⟨paint,proper,_⟩ := relaxed_fixed_anchors scope
  exact ⟨paint,proper⟩

end CanonicalResidual.ColourApexFold.CrownSideThreshold
