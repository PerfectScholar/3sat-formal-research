import ResidualWideRelativeColourReportBarrier

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_agree region_closed componentQuery)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open TwoTerminal (localRows mem_local)
open PhaseJoin.Cofactor
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)

namespace Incidence
export TwoTerminal.SignedIncidence.Components
  (atSeed hop block_walk discover_mem discover_nodup catalogue_ready catalogue_closed seed_hit seed_catalogued)
end Incidence

set_option maxHeartbeats 1050000

def Together (f : CNF Nat) (x y : Nat) : Prop :=
  ∃ r ∈ f,(∃ bit : Bool,(x,bit) ∈ r) ∧ (∃ bit : Bool,(y,bit) ∈ r)

structure ColourScaffold (code : Nat ↪ Nat) (g : Graph) (f : CNF Nat) : Prop where
  names : ∀ n ∈ f.distinctVars, ∃ v ∈ g.1,∃ c : Color,n = code (key v c)
  within : ∀ v ∈ g.1,∀ c d : Color,Together f (code (key v c)) (code (key v d))
  cross : ∀ u v,adjacent g u v = true → ∀ c : Color,Together f (code (key u c)) (code (key v c))
  step : ∀ {u v : Nat} {c d : Color},Together f (code (key u c)) (code (key v d)) →
    u = v ∨ adjacent g u v = true

private theorem same_key {code : Nat ↪ Nat} {u v : Nat} {c d : Color}
    (eq : code (key u c) = code (key v d)) : u = v ∧ c = d := key_eq.mp (code.injective eq)

private theorem report_names {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (ready : Ready batch) (reports : ReportsAt code g batch) {r : Report} (hr : r ∈ batch.2) :
    ∃ v ∈ g.1,∀ n, n ∈ r.1 ↔ ∃ c : Color,n = code (key v c) := by
  obtain ⟨v,hv,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
  refine ⟨v,hv,fun n => ?_⟩
  rw [report_scope ready hr shape]
  constructor
  · intro hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    obtain ⟨c,rfl⟩ := scope_mem.mp ((shape.1 x).mp hx)
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact List.mem_map_of_mem ((shape.1 _).mpr (in_scope v c))

private theorem report_covers_keys {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (ready : Ready batch) (reports : ReportsAt code g batch) {v : Nat} (hv : v ∈ g.1) :
    ∃ r ∈ batch.2,∀ c : Color,code (key v c) ∈ r.1 := by
  obtain ⟨d,hd,b,shape⟩ := reports.covers v hv
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hd
  have data : DataAt code r.2.2 v b := eq.symm ▸ shape
  exact ⟨r,hr,fun c => (report_scope ready hr data).symm ▸
    List.mem_map_of_mem ((data.1 _).mpr (in_scope v c))⟩

private theorem shape_used {batch : Batch} {r : Report} (hr : r ∈ batch.2) :
    Components.shape r.1 ∈ Components.scaffold batch :=
  List.mem_append_right _ (List.mem_map_of_mem hr)

private theorem tagged_exterior_row {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (frame : batch.1 = (exterior g).relabel code) {e : Edge} (he : e ∈ g.2) (c : Color) :
    Clause.relabel code (forbid e c) ∈ Components.scaffold batch := by
  apply List.mem_append_left
  rw [frame]
  exact List.mem_map_of_mem (outside_used he c)

private theorem tagged_exterior_name {code : Nat ↪ Nat} {e : Edge} {c : Color} {l : Literal Nat}
    (used : l ∈ Clause.relabel code (forbid e c)) :
    l.1 = code (key e.1 c) ∨ l.1 = code (key e.2 c) := by
  change l ∈ [(code (key e.1 c),false),(code (key e.2 c),false)] at used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem scaffold_colour_data {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) :
    ColourScaffold code g (Components.scaffold batch) := by
  constructor
  · intro n hn
    obtain ⟨row,used,bit,placed⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hn)
    rcases List.mem_append.mp used with exterior_ | report
    · rw [reports.frame] at exterior_
      obtain ⟨original,listed,rfl⟩ := List.mem_map.mp exterior_
      obtain ⟨e,edge,c,rfl⟩ := outside_data listed
      have sites := good.edges_scoped e edge
      rcases tagged_exterior_name placed with eq | eq
      · exact ⟨e.1,sites.1,c,eq⟩
      · exact ⟨e.2,sites.2,c,eq⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp report
      obtain ⟨v,hv,scopeR⟩ := report_names ready reports hr
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp placed
      obtain ⟨c,tagged⟩ := (scopeR m).mp hm
      exact ⟨v,hv,c,(congrArg Prod.fst eq).symm.trans tagged⟩
  · intro v hv c d
    obtain ⟨r,hr,scopeR⟩ := report_covers_keys ready reports hv
    exact ⟨_,shape_used hr,⟨true,List.mem_map_of_mem (scopeR c)⟩,⟨true,List.mem_map_of_mem (scopeR d)⟩⟩
  · intro u v adj c
    rcases (adjacent_iff ..).mp adj with oriented | flipped
    · exact ⟨_,tagged_exterior_row reports.frame oriented c,⟨false,List.mem_cons_self⟩,
        ⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
    · exact ⟨_,tagged_exterior_row reports.frame flipped c,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩,
        ⟨false,List.mem_cons_self⟩⟩
  · rintro u v c d ⟨row,used,⟨p,hp⟩,⟨q,hq⟩⟩
    rcases List.mem_append.mp used with exterior_ | report
    · rw [reports.frame] at exterior_
      obtain ⟨original,listed,rfl⟩ := List.mem_map.mp exterior_
      obtain ⟨e,edge,k,rfl⟩ := outside_data listed
      rcases tagged_exterior_name hp with e1 | e1 <;> rcases tagged_exterior_name hq with e2 | e2
      · exact Or.inl ((same_key e1).1.trans (same_key e2).1.symm)
      · exact Or.inr ((adjacent_iff ..).mpr (Or.inl (by simpa only [(same_key e1).1,(same_key e2).1] using edge)))
      · exact Or.inr ((adjacent_iff ..).mpr (Or.inr (by simpa only [(same_key e1).1,(same_key e2).1] using edge)))
      · exact Or.inl ((same_key e1).1.trans (same_key e2).1.symm)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp report
      obtain ⟨w,_,scopeR⟩ := report_names ready reports hr
      obtain ⟨x,hx,xEq⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,yEq⟩ := List.mem_map.mp hq
      obtain ⟨a,aEq⟩ := (scopeR _).mp hx
      obtain ⟨b,bEq⟩ := (scopeR _).mp hy
      exact Or.inl ((same_key ((congrArg Prod.fst xEq).symm.trans aEq)).1.trans
        (same_key ((congrArg Prod.fst yEq).symm.trans bEq)).1.symm)

theorem shared_colour_survives (code : Nat ↪ Nat) (u v : Nat) {held : Names} (small : held.length ≤ 2) :
    ∃ c : Color, code (key u c) ∉ held ∧ code (key v c) ∉ held := by
  classical
  by_contra failure
  have each (c : Color) : ∃ n ∈ held,n = code (key u c) ∨ n = code (key v c) := by
    by_cases hu : code (key u c) ∈ held
    · exact ⟨_,hu,Or.inl rfl⟩
    · have hv : code (key v c) ∈ held := by
        by_contra off
        exact failure ⟨c,hu,off⟩
      exact ⟨_,hv,Or.inr rfl⟩
  choose picked used comesFrom using each
  have inj : Function.Injective picked := by
    intro c d eq
    rcases comesFrom c with lc | lc <;> rcases comesFrom d with rd | rd <;>
      exact (same_key (lc.symm.trans (eq.trans rd))).2
  have count := ((List.nodup_finRange 3).map inj).length_le_of_subset (l₂ := held) (fun n hn => by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hn
    exact used c)
  simp only [List.length_map,List.length_finRange] at count
  omega

private theorem areas_unheld (f : CNF Nat) : SharedCutLayout.areas f [] = regions f := by
  unfold SharedCutLayout.areas regions SharedCutLayout.query componentQuery
  simp

private theorem cut_active {f : CNF Nat} {held : Names} {n : Nat} :
    n ∈ Blocks.active (SharedCutLayout.query f held) ↔ n ∈ f.distinctVars ∧ n ∉ held := by
  simp [Blocks.active,SharedCutLayout.query]

private theorem cut_scope {f : CNF Nat} {held b : Names} (hb : b ∈ SharedCutLayout.areas f held) :
    b ⊆ Blocks.active (SharedCutLayout.query f held) := Blocks.block_scope (Incidence.discover_mem.mp hb)

private theorem cut_seed {f : CNF Nat} {held b : Names} (hb : b ∈ SharedCutLayout.areas f held) :
    ∃ n,n ∈ b := by
  obtain ⟨n,live,rfl⟩ := Blocks.block_cases (Incidence.discover_mem.mp hb)
  exact ⟨n,(Blocks.offer_mem live).mpr (Blocks.reach_active live _).1⟩

private theorem cut_cover {f : CNF Nat} {held : Names} {n : Nat}
    (live : n ∈ f.distinctVars) (off : n ∉ held) : ∃ b ∈ SharedCutLayout.areas f held,n ∈ b := by
  have used := cut_active.mpr ⟨live,off⟩
  exact ⟨_,Incidence.discover_mem.mpr (Incidence.seed_catalogued used),Incidence.seed_hit used⟩

private theorem cut_agree {f : CNF Nat} {held a b : Names} (ha : a ∈ SharedCutLayout.areas f held)
    (hb : b ∈ SharedCutLayout.areas f held) {x : Nat} (hx : x ∈ a) (hy : x ∈ b) : a = b :=
  Blocks.overlap_equal (Incidence.catalogue_ready _) (Incidence.discover_mem.mp ha) (Incidence.discover_mem.mp hb) hx hy

private theorem cut_follow {f : CNF Nat} {held b : Names} {x y : Nat}
    (hb : b ∈ SharedCutLayout.areas f held) (hx : x ∈ b) (paired : Together f x y) (off : y ∉ held) : y ∈ b := by
  obtain ⟨r,hr,⟨a,ha⟩,⟨d,hd⟩⟩ := paired
  have hLive : y ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,d,hd⟩)
  have allowed := (Blocks.mem_active.mp (cut_active.mpr ⟨hLive,off⟩)).2
  exact Incidence.catalogue_closed (Incidence.discover_mem.mp hb) r (mem_local.mpr ⟨hr,(x,a),ha,hx⟩) (y,d) hd allowed

private theorem cut_walk_from {f : CNF Nat} {held b : Names} {x y : Nat}
    (hb : b ∈ SharedCutLayout.areas f held) (hx : x ∈ b) (hy : y ∈ b) :
    Relation.ReflTransGen (Incidence.hop (SharedCutLayout.query f held)) x y := by
  have live := cut_scope hb hx
  have based : Incidence.atSeed (SharedCutLayout.query f held) x ∈ SharedCutLayout.areas f held :=
    Incidence.discover_mem.mpr (Incidence.seed_catalogued live)
  have eq := cut_agree based hb (Incidence.seed_hit live) hx
  exact Incidence.block_walk live eq hy

private theorem cut_sub_original {f : CNF Nat} {held small old : Names} {x : Nat}
    (hs : small ∈ SharedCutLayout.areas f held) (ho : old ∈ SharedCutLayout.areas f [])
    (hx : x ∈ small) (hOld : x ∈ old) : small ⊆ old := by
  have lift {n : Nat} (path : Relation.ReflTransGen (Incidence.hop (SharedCutLayout.query f held)) x n) :
      n ∈ old := by
    induction path with
    | refl => exact hOld
    | tail _ link ih => exact cut_follow ho ih link.2 List.not_mem_nil
  exact fun _ hn => lift (cut_walk_from hs hx hn)

private theorem cut_entire_site {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held area : Names} {v : Nat}
    (structure_ : ColourScaffold code g f) (ha : area ∈ SharedCutLayout.areas f held)
    (hv : v ∈ g.1) {c : Color} (hc : code (key v c) ∈ area) (d : Color)
    (off : code (key v d) ∉ held) : code (key v d) ∈ area :=
  cut_follow ha hc (structure_.within v hv c d) off

private theorem cut_lifts_original {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held area old : Names}
    (structure_ : ColourScaffold code g f) (small : held.length ≤ 2)
    (ha : area ∈ SharedCutLayout.areas f held) (ho : old ∈ SharedCutLayout.areas f [])
    {x : Nat} (hx : x ∈ area) (hxOld : x ∈ old) : ∀ n ∈ old,n ∉ held → n ∈ area := by
  let readyAt (m : Nat) := ∃ v ∈ g.1,∃ c : Color,m = code (key v c) ∧
    ∀ d : Color,code (key v d) ∉ held → code (key v d) ∈ area
  have stepPath {n : Nat} (path : Relation.ReflTransGen (Incidence.hop (SharedCutLayout.query f [])) x n) :
      readyAt n := by
    induction path with
    | refl =>
      obtain ⟨v,hv,c,rfl⟩ := structure_.names x (cut_active.mp (cut_scope ha hx)).1
      exact ⟨v,hv,c,rfl,cut_entire_site structure_ ha hv hx⟩
    | @tail y z _ link ih =>
      obtain ⟨v,_,c,rfl,known⟩ := ih
      obtain ⟨w,hw,d,rfl⟩ := structure_.names z (cut_active.mp link.1).1
      refine ⟨w,hw,d,rfl,?_⟩
      rcases structure_.step link.2 with rfl | adj
      · exact known
      · obtain ⟨k,offV,offW⟩ := shared_colour_survives code v w small
        have pass := cut_follow ha (known k offV) (structure_.cross _ _ adj k) offW
        exact cut_entire_site structure_ ha hw pass
  intro n hn off
  obtain ⟨v,_,c,rfl,done⟩ := stepPath (cut_walk_from ho hxOld hn)
  exact done c off

theorem cut_area_exact {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held area old : Names}
    (structure_ : ColourScaffold code g f) (small : held.length ≤ 2)
    (ha : area ∈ SharedCutLayout.areas f held) (ho : old ∈ SharedCutLayout.areas f [])
    {x : Nat} (hx : x ∈ area) (hxOld : x ∈ old) (n : Nat) :
    n ∈ area ↔ n ∈ old ∧ n ∉ held :=
  ⟨fun hn => ⟨cut_sub_original ha ho hx hxOld hn,(cut_active.mp (cut_scope ha hn)).2⟩,
    fun ⟨prior,off⟩ => cut_lifts_original structure_ small ha ho hx hxOld n prior off⟩

theorem old_area_has_survivor {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held old : Names}
    (structure_ : ColourScaffold code g f) (small : held.length ≤ 2)
    (ho : old ∈ SharedCutLayout.areas f []) : ∃ x ∈ old,x ∉ held := by
  obtain ⟨n,hn⟩ := cut_seed ho
  obtain ⟨v,hv,c,rfl⟩ := structure_.names n (cut_active.mp (cut_scope ho hn)).1
  obtain ⟨d,off,_⟩ := shared_colour_survives code v v small
  exact ⟨_,cut_entire_site structure_ ho hv hn d List.not_mem_nil,off⟩

private theorem length_le_of_matching {α β : Type} {xs : List α} {ys : List β} {matches_ : α → β → Prop}
    [DecidableEq α] (nd : xs.Nodup) (total : ∀ x ∈ xs,∃ y ∈ ys,matches_ x y)
    (unique : ∀ x ∈ xs,∀ z ∈ xs,∀ y ∈ ys,matches_ x y → matches_ z y → x = z) :
    xs.length ≤ ys.length := by
  classical
  by_cases no : xs = []
  · simp [no]
  · obtain ⟨input,inList⟩ := List.exists_mem_of_ne_nil _ no
    let move (x : α) := if h : x ∈ xs then (total x h).choose else (total input inList).choose
    have picked (x : α) (hx : x ∈ xs) : move x ∈ ys ∧ matches_ x (move x) := by
      simpa only [move,dite_eq_left hx] using (total x hx).choose_spec
    have injects (x : α) (hx : x ∈ xs) (z : α) (hz : z ∈ xs) (eq : move x = move z) : x = z :=
      unique x hx z hz _ (picked x hx).1 (picked x hx).2 (eq.symm ▸ (picked z hz).2)
    have count := (nd.map_on injects).length_le_of_subset (l₂ := ys) (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (picked a ha).1)
    simpa only [List.length_map] using count

theorem colour_cut_count {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {held : Names}
    (structure_ : ColourScaffold code g f) (small : held.length ≤ 2) :
    (SharedCutLayout.areas f held).length = (regions f).length := by
  rw [← areas_unheld f]
  let meet (a b : Names) : Prop := ∃ n ∈ a,n ∈ b
  have old_to_new (old : Names) (ho : old ∈ SharedCutLayout.areas f []) :
      ∃ area ∈ SharedCutLayout.areas f held,meet old area := by
    obtain ⟨x,hx,off⟩ := old_area_has_survivor structure_ small ho
    obtain ⟨area,ha,found⟩ := cut_cover (cut_active.mp (cut_scope ho hx)).1 off
    exact ⟨area,ha,x,hx,found⟩
  have new_to_old (area : Names) (ha : area ∈ SharedCutLayout.areas f held) :
      ∃ old ∈ SharedCutLayout.areas f [],meet area old := by
    obtain ⟨x,hx⟩ := cut_seed ha
    obtain ⟨old,ho,found⟩ := cut_cover (cut_active.mp (cut_scope ha hx)).1 (held := []) List.not_mem_nil
    exact ⟨old,ho,x,hx,found⟩
  apply Nat.le_antisymm
  · apply length_le_of_matching (Incidence.discover_nodup _) new_to_old
    rintro a ha b hb old ho ⟨x,xa,xo⟩ ⟨y,yb,yo⟩
    have ya := (cut_area_exact structure_ small ha ho xa xo y).mpr ⟨yo,(cut_active.mp (cut_scope hb yb)).2⟩
    exact cut_agree ha hb ya yb
  · apply length_le_of_matching (Incidence.discover_nodup _) old_to_new
    rintro a ha b hb area hs ⟨x,xa,xe⟩ ⟨y,yb,ye⟩
    exact cut_agree ha hb (cut_sub_original hs ha xe xa ye) yb

theorem colour_cut_catalogues_empty {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) :
    Articulation.catalogue batch = [] ∧ PairCut.catalogue batch = [] := by
  have data := scaffold_colour_data good ready reports
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro p used
    obtain ⟨_,eq,more⟩ := Articulation.catalogue_exact.mp used
    rw [eq,← SharedCutLayout.areas_single,colour_cut_count data (held := [p.1]) (by simp)] at more
    exact (Nat.lt_irrefl _) more
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro p used
    obtain ⟨_,eq,more⟩ := PairCut.catalogue_exact.mp used
    rw [eq,← PairCut.areas_pair,colour_cut_count data (held := [p.1.1,p.1.2]) (by simp)] at more
    exact (Nat.lt_irrefl _) more

namespace CNFInput

theorem raw_pairCut_is_components {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) (rankCap : Nat) :
    PairCut.decide rankCap batch = Components.decide rankCap batch := by
  obtain ⟨one,two⟩ := colour_cut_catalogues_empty good (LocalRank.Tables.collect_spec hit).1
    (raw_collected_reports good hit)
  simp [PairCut.decide,PairCut.scan,Articulation.scan,one,two]

theorem observed_raw_skip_to_components (f : CNF Nat) (rankCap : Nat) :
    ContextElimination.decide rankCap (observedRaw f) = Components.decide rankCap (observedRaw f) := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  exact (observed_raw_skip_to_pairCut f rankCap).trans (raw_pairCut_is_components (attack_graph_frame f) hit rankCap)

def observedComponents (rankCap : Nat) (f : CNF Nat) : Option Bool :=
  Components.decide rankCap (observedRaw f)

private abbrev C := encCNF
private abbrev B := encBool
private abbrev T := encPair C (encList (encPair (encList encNat) (encPair C C)))

attribute [local irreducible] ComputableInPolyTime encPair encList Components.decide observedRaw in
theorem observed_components_poly (rankCap : Nat) :
    ComputableInPolyTime (observedComponents rankCap) C (encOption B) := by
  have solve : ComputableInPolyTime (Components.decide rankCap) T (encOption B) :=
    Components.decide_poly rankCap
  exact solve.comp observed_raw_poly

theorem observed_components_exact {rankCap : Nat} {f : CNF Nat} {answer : Bool}
    (hit : observedComponents rankCap f = some answer) : answer = true ↔ f.Satisfiable :=
  (Components.decide_exact (LocalRank.Tables.collect_spec (observed_raw_hit f)).1 hit).trans (observed_raw_exact f)

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
