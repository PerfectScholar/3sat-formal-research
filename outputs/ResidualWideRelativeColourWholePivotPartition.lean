import ResidualWideRelativeColourPaddedPivotCut

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open Entry.Exterior (Batch Ready)
open SharedPivot (phase)
open AffineAbsorption (State)
open PhaseJoin.Cofactor
open TwoTerminal (mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed componentQuery)

set_option maxHeartbeats 1300000

private theorem unheld_areas (f : CNF Nat) : SharedCutLayout.areas f [] = regions f := by
  simp [SharedCutLayout.areas,SharedCutLayout.query,regions,componentQuery]

private theorem region_has_live {f : CNF Nat} {ns : Names} (used : ns ∈ regions f) {n : Nat} (hn : n ∈ ns) :
    n ∈ f.vars := cut_membership ((unheld_areas f).symm ▸ used) hn |>.1

private theorem pair_left_live {f : CNF Nat} {u v : Nat} (pair : Together f u v) : u ∈ f.vars := by
  obtain ⟨r,hr,⟨a,ha⟩,_⟩ := pair
  exact CNF.mem_vars.mpr ⟨r,hr,a,ha⟩

private theorem old_step {f : CNF Nat} {ns : Names} (used : ns ∈ regions f) {u v : Nat}
    (root : u ∈ ns) (pair : Together f u v) : v ∈ ns := by
  obtain ⟨r,hr,⟨a,ha⟩,⟨_,hb⟩⟩ := pair
  exact region_closed used (mem_local.mpr ⟨hr,(u,a),ha,root⟩) hb

private theorem cut_area_maps_to_old {oldFormula newFormula : CNF Nat} {held old ns : Names}
    (together : ∀ u v,Together newFormula u v → Together oldFormula u v)
    (oldPart : old ∈ regions oldFormula) (newPart : ns ∈ SharedCutLayout.areas newFormula held)
    {root : Nat} (rootOld : root ∈ old) (rootNew : root ∈ ns) : ns ⊆ old := by
  have live := Blocks.block_scope (Incidence.discover_mem.mp newPart) rootNew
  have same := Blocks.overlap_equal (Incidence.catalogue_ready _) (Incidence.seed_catalogued live)
    (Incidence.discover_mem.mp newPart) (Incidence.seed_hit live) rootNew
  have reach {n : Nat} (walk : Relation.ReflTransGen (Incidence.hop (SharedCutLayout.query newFormula held)) root n) : n ∈ old := by
    induction walk with
    | refl => exact rootOld
    | tail _ link prior => exact old_step oldPart prior (together _ _ link.2)
  exact fun _ hn => reach (Incidence.block_walk live same hn)

theorem phase_cut_region_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    {old held ns : Names} (small : held.length ≤ 2) (oldPart : old ∈ regions (Components.scaffold batch))
    (newPart : ns ∈ SharedCutLayout.areas (MixedComponents.scaffold (Repair.expose s)) held)
    {root : Nat} (rootOld : root ∈ old) (rootNew : root ∈ ns) (n : Nat) :
    n ∈ ns ↔ n ∈ old ∧ n ≠ pivotKey code x i ∧ n ∉ held := by
  have original := scaffold_colour_data good ready reports
  have more := cut_area_maps_to_old (fun _ _ h => exposed_phase_together_old good ready reports hit h) oldPart newPart rootOld rootNew
  constructor
  · intro used
    obtain ⟨inFormula,off⟩ := cut_membership newPart used
    obtain ⟨_,_,_,_,apart⟩ := exposed_phase_names good ready reports hit inFormula
    exact ⟨more used,apart,off⟩
  · rintro ⟨inside,apart,off⟩
    obtain ⟨u,hu,c,rfl⟩ := original.names root (CNF.mem_distinctVars.mpr (region_has_live oldPart rootOld))
    obtain ⟨v,_,d,rfl⟩ := original.names n (CNF.mem_distinctVars.mpr (region_has_live oldPart inside))
    exact pivot_phase_cut_reaches good ready reports hx twin hit small newPart hu rootNew
      (vertex_walk_of_region original oldPart rootOld inside) apart off

theorem phase_scope_of_old {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    {old : Names} (oldPart : old ∈ regions (Components.scaffold batch)) :
    ∃ ns ∈ MixedComponents.scopes (Repair.expose s), ∀ n,n ∈ ns ↔ n ∈ old ∧ n ≠ pivotKey code x i := by
  let original := scaffold_colour_data good ready reports
  have old' : old ∈ SharedCutLayout.areas (Components.scaffold batch) [] := (unheld_areas _).symm ▸ oldPart
  obtain ⟨n,hn,apart⟩ := old_area_has_survivor original (held := [pivotKey code x i]) (by simp) old'
  obtain ⟨v,hv,c,rfl⟩ := original.names n (CNF.mem_distinctVars.mpr (region_has_live oldPart hn))
  have sits := pivot_exterior_key good ready reports hv i c value (fun eq => apart (List.mem_singleton.mpr eq))
  obtain ⟨row,hr,b,hl⟩ := CNF.mem_vars.mp sits
  have visible : code (key v c) ∈ (MixedComponents.scaffold (Repair.expose s)).vars :=
    CNF.mem_vars.mpr ⟨row,List.mem_append_left _ (assembled_exterior_subset hit hr),b,hl⟩
  obtain ⟨ns,used,found⟩ := region_cover visible
  have region' : ns ∈ SharedCutLayout.areas (MixedComponents.scaffold (Repair.expose s)) [] :=
    (unheld_areas _).symm ▸ used
  exact ⟨ns,used,fun y => by simpa using phase_cut_region_exact good ready reports hx twin hit (by simp) oldPart region' hn found y⟩

theorem old_component_contains_sites {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {old : Names}
    (shape : ColourScaffold code g f) (used : old ∈ regions f) : colourSites code (componentGraph code g old).1 ⊆ old := by
  intro n found
  obtain ⟨v,hv,fromSite⟩ := List.mem_flatMap.mp found
  obtain ⟨live,inside⟩ := List.mem_filter.mp hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp fromSite
  obtain ⟨c,rfl⟩ := scope_mem.mp hx
  exact old_step used (List.contains_iff_mem.mp inside) (shape.within v live 0 c)

theorem unconditioned_scope_covers_old {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {old : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (used : old ∈ regions (Components.scaffold batch))
    {s : State} (hit : Entry.assemble batch = some s) : ∃ ns ∈ MixedComponents.scopes (Repair.expose s),old ⊆ ns := by
  have original := scaffold_colour_data good ready reports
  have target := exposed_colour_scaffold good ready reports hit
  obtain ⟨m,hm⟩ := cut_seed_name ((unheld_areas _).symm ▸ used)
  obtain ⟨u,hu,c,rfl⟩ := original.names m (CNF.mem_distinctVars.mpr (region_has_live used hm))
  obtain ⟨ns,part,seed⟩ := region_cover (pair_left_live (target.within u hu c c))
  have center := old_step part seed (target.within u hu c 0)
  refine ⟨ns,part,fun n hn => ?_⟩
  obtain ⟨v,hv,d,rfl⟩ := original.names n (CNF.mem_distinctVars.mpr (region_has_live used hn))
  have progress {w : Nat} (p : VertexWalk g u w) : code (key w 0) ∈ ns := by
    induction p with
    | refl => exact center
    | tail _ edge ih => exact old_step part ih (target.cross _ _ edge 0)
  exact old_step part (progress (vertex_walk_of_region original used hm hn)) (target.within v hv 0 d)

private theorem side_touches {s : State} {ns : Names} {n : Nat}
    (live : n ∈ (MixedComponents.scaffold (MixedComponents.localState s ns)).vars) :
    ∃ x ∈ ns,Together (MixedComponents.scaffold s) n x := by
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with ordinary | affine
  · obtain ⟨old,l,used,hit⟩ := mem_local.mp ordinary
    exact ⟨l.1,hit,r,List.mem_append_left _ old,⟨bit,hl⟩,⟨l.2,used⟩⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp affine
    obtain ⟨old,touch⟩ := List.mem_filter.mp he
    obtain ⟨x,hx,within⟩ := List.any_eq_true.mp touch
    exact ⟨x,List.contains_iff_mem.mp within,_,List.mem_append_right _ (List.mem_map_of_mem old),
      ⟨bit,hl⟩,⟨true,List.mem_map_of_mem hx⟩⟩

theorem whole_phase_pair_peel_fixed {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) (k : Nat) :
    Peel.reduceForSolve k (Repair.expose s) = Repair.expose s := by
  let out := Repair.expose s
  let f := MixedComponents.scaffold out
  have scarce (p : Peel.Pins) : (Peel.sides out p).length ≤ 1 := by
    let selected := (BinaryTorsoPath.TwoCut.regions (Peel.cut out p)).filter (Peel.joinsBoth out p)
    have area {ns : Names} (used : ns ∈ selected) : ns ∈ SharedCutLayout.areas f [p.1,p.2] := by
      rw [PairCut.areas_pair]
      exact (List.mem_filter.mp used).1
    have touches {ns : Names} (used : ns ∈ selected) : ∃ n ∈ ns,Together (Components.scaffold batch) p.1 n := by
      have joined : Peel.joinsBoth out p ns = true := (List.mem_filter.mp used).2
      obtain ⟨n,hn,paired⟩ := side_touches (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp joined).1)
      exact ⟨n,hn,exposed_phase_together_old good ready reports hit paired⟩
    have unique : selected.Nodup := (Incidence.discover_nodup (BinaryTorsoPath.TwoCut.hidden (Peel.cut out p))).filter _
    change (selected.mergeSort _).length ≤ 1
    rw [List.length_mergeSort]
    by_cases empty : selected = []
    · simp [empty]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨u,hu,edge⟩ := touches ha
    obtain ⟨old,oldPart,start⟩ := region_cover (pair_left_live edge)
    have anchored := old_step oldPart start edge
    have sub : selected ⊆ [a] := by
      intro b hb
      obtain ⟨v,hv,other⟩ := touches hb
      obtain ⟨live,off⟩ := cut_membership (area hb) hv
      obtain ⟨_,_,_,_,present⟩ := exposed_phase_names good ready reports hit live
      have shared := (phase_cut_region_exact good ready reports hx twin hit (by simp) oldPart (area ha) anchored hu v).mpr
        ⟨old_step oldPart start other,present,off⟩
      exact List.mem_singleton.mpr (Blocks.overlap_equal (Incidence.catalogue_ready _)
        (Incidence.discover_mem.mp (area hb)) (Incidence.discover_mem.mp (area ha)) hv shared)
    exact unique.length_le_of_subset sub
  have none : Peel.pick k out = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro p _
    have h := scarce p
    have below : ¬ 2 ≤ (Peel.sides out p).length := by omega
    simp only [Peel.around,ite_eq_right below]
  have still (p : State × Bool) (eq : p.1 = out) : (Peel.solveTick k p).1 = out := by
    rcases Peel.solve_tick_moves k p with fixed | moved
    · exact fixed.trans eq
    · rw [moved,eq,Peel.step,none,Option.elim_none]
  have iterate (n : Nat) : (((Peel.solveTick k)^[n]) (out,false)).1 = out := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact still _ ih
  exact iterate _

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
