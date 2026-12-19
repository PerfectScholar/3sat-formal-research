import ResidualWideRelativeColourComponentRank

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Ready)
open PhaseJoin
open PhaseJoin.Cofactor
open AffineAbsorption (State)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed region_agree componentQuery)
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)

namespace Repair
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair (expose)
end Repair

namespace MixedComponents
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold rowSupport localState scopes solveDirect solve_direct_poly solve_direct_exact solveBlock)
end MixedComponents

namespace Peel
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel
  (Pins sides cut joinsBoth around offer pick step reduceForSolve solveTick solve_tick_moves side_scope attempt)
end Peel

set_option maxHeartbeats 1000000

private theorem coefficient_absent {ns : Names} {n : Nat} (out : n ∉ ns) : XORSAT.coefficient ns n = false := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    have other : n ≠ x := fun eq => out (eq.symm ▸ List.mem_cons_self)
    have absent : n ∉ xs := fun h => out (List.mem_cons_of_mem _ h)
    change Decidable.decide (x = n) + XORSAT.coefficient xs n = false
    simp only [Ne.symm other,decide_false,ih absent]
    rfl

private theorem normalize_origin {s : State} {e : AffineEquation Nat}
    (he : e ∈ AffineRows.project s.1 []) : ∃ original ∈ s.1, e.vars ⊆ original.vars := by
  change e ∈ AffineRows.normalize (XORSAT.labels s.1) s.1 at he
  obtain ⟨original,used,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1
  refine ⟨original,used,fun n hn => ?_⟩
  by_contra no
  exact Bool.false_ne_true ((coefficient_absent no).symm.trans (List.mem_filter.mp hn).2)

theorem exposed_affine_scoped {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) {e : AffineEquation Nat} (he : e ∈ (Repair.expose s).1) :
    ∃ v ∈ g.1,e.vars ⊆ (scope v).map code := by
  change e ∈ AffineRows.project s.1 (AffineAbsorption.hidden (s,[])) at he
  rw [assembled_project_uses_no_hidden good ready reports hit] at he
  obtain ⟨original,used,sub⟩ := normalize_origin he
  obtain ⟨v,hv,names⟩ := assembled_affine_scoped ready reports hit used
  exact ⟨v,hv,fun _ h => names (sub h)⟩

private theorem local_failure (code : Nat ↪ Nat) (g : Graph) (v : Nat) :
    ∃ a b : Nat → Bool, (parityBoard code g).Holds a ∧ ¬ (taggedEquation code v).Holds b ∧
      ∀ n ≠ code (key v 0), a n = b n := by
  let goodBits (_ : Nat) (c : Color) := c == 0
  let badBits (u : Nat) (c : Color) := (u != v) && goodBits u c
  obtain ⟨a,goodRead,goodOutside⟩ := lift_bits code goodBits (fun _ => false)
  obtain ⟨b,badRead,badOutside⟩ := lift_bits code badBits (fun _ => false)
  refine ⟨a,b,?_,?_,?_⟩
  · intro e he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    change ([a (code (key u 0)),a (code (key u 1)),a (code (key u 2))] : List Bool).sum = true
    rw [goodRead,goodRead,goodRead]
    decide
  · change ([b (code (key v 0)),b (code (key v 1)),b (code (key v 2))] : List Bool).sum ≠ true
    simp [badRead,badBits,Bool.zero_eq_false]
  · intro n off
    by_cases named : ∃ u d,n = code (key u d)
    · obtain ⟨u,d,rfl⟩ := named
      by_cases same : u = v
      · subst u
        have other : d ≠ 0 := fun h => off (congrArg (fun c : Color => code (key v c)) h)
        simp [goodRead,badRead,badBits,goodBits,other]
      · simp [goodRead,badRead,badBits,same]
    · rw [goodOutside _ named,badOutside _ named]

theorem parity_board_labels_lower {code : Nat ↪ Nat} {g : Graph} {rows : XORSAT.System}
    (unique : g.1.Nodup) (same : ∀ a,rows.Holds a ↔ (parityBoard code g).Holds a) :
    g.1.length ≤ (XORSAT.labels rows).length := by
  let colorZero (v : Nat) := code (key v 0)
  have inj : Function.Injective colorZero := fun _ _ eq => (key_eq.mp (code.injective eq)).1
  have subset : g.1.map colorZero ⊆ XORSAT.labels rows := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    by_contra missing
    change code (key v 0) ∉ XORSAT.labels rows at missing
    obtain ⟨a,b,ha,hb,agree⟩ := local_failure code g v
    have preserve : rows.Holds b := by
      intro e he
      have fit := (same a).mpr ha e he
      unfold AffineEquation.Holds at fit ⊢
      rwa [List.map_congr_left (l := e.vars) (f := a) (g := b) fun n hn =>
        agree n (fun eq => missing (XORSAT.mem_labels.mpr ⟨e,he,eq ▸ hn⟩))] at fit
    exact hb ((same b).mp preserve _ (List.mem_map_of_mem hv))
  simpa only [List.length_map] using (unique.map inj).length_le_of_subset subset

theorem exposed_full_site {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) {v : Nat} (hv : v ∈ g.1) :
    ∃ e ∈ (Repair.expose s).1,(scope v).map code ⊆ e.vars := by
  classical
  have exactBoard (w : Nat → Bool) : (Repair.expose s).1.Holds w ↔ (parityBoard code g).Holds w :=
    assembled_project_board_exact good ready reports hit w
  obtain ⟨a,b,live,fault,agrees⟩ := local_failure code g v
  have misses : ¬ (Repair.expose s).1.Holds b := fun hs => fault ((exactBoard b).mp hs _ (List.mem_map_of_mem hv))
  obtain ⟨e,he,failed⟩ : ∃ e ∈ (Repair.expose s).1, ¬ e.Holds b := by
    by_contra no
    exact misses (fun e he => Classical.byContradiction (fun bad => no ⟨e,he,bad⟩))
  obtain ⟨u,_,within⟩ := exposed_affine_scoped good ready reports hit he
  have same : u = v := by
    by_contra diff
    have ea := (exactBoard a).mpr live e he
    have copy : e.vars.map a = e.vars.map b := by
      apply List.map_congr_left
      intro n hn
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (within hn)
      obtain ⟨c,rfl⟩ := scope_mem.mp hx
      exact agrees _ (fun eq => diff (key_eq.mp (code.injective eq)).1)
    exact failed (by rwa [AffineEquation.Holds,← copy])
  subst u
  have wide : ¬ e.vars.length ≤ 2 := fun narrow => failed
    (parity_has_no_narrow_constraint narrow (fun w hw => (exactBoard w).mpr hw e he) b)
  have noDup : e.vars.Nodup :=
    (XORSAT.nodup_labels s.1).sublist (AffineRows.project_board s.1 (AffineAbsorption.hidden (s,[])) e he)
  refine ⟨e,he,fun n hn => ?_⟩
  by_contra absent
  have squeezed := (List.nodup_cons.mpr ⟨absent,noDup⟩).length_le_of_subset (l₂ := (scope v).map code)
    (fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ hn) (fun h => within h))
  simp [scope] at squeezed
  omega

private theorem assembled_clause_scope {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (ready : Ready batch) (reports : ReportsAt code g batch) (hit : Entry.assemble batch = some s)
    {r : Clause Nat} (hr : r ∈ s.2) :
    (∃ e ∈ g.2,∃ c : Color,r = Clause.relabel code (forbid e c)) ∨
      (∃ v ∈ g.1,∀ l ∈ r,l.1 ∈ (scope v).map code) := by
  obtain ⟨_,rfl⟩ := assemble_parts hit
  rcases List.mem_append.mp hr with exterior_ | local_
  · rw [reports.frame] at exterior_
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp exterior_
    obtain ⟨e,used,c,rfl⟩ := outside_data seen
    exact Or.inl ⟨e,used,c,rfl⟩
  · obtain ⟨part,listed,used⟩ := List.mem_flatMap.mp local_
    obtain ⟨report,seen,reply⟩ := List.mem_filterMap.mp listed
    obtain ⟨v,hv,b,shape⟩ := reports.every _ (List.mem_map_of_mem seen)
    refine Or.inr ⟨v,hv,fun l hl => ?_⟩
    have inside : l.1 ∈ report.1 := ((WideRelativeCompletion.compile_fits reply).2.1.2 r used).2 l hl
    rw [report_scope ready seen shape] at inside
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp inside
    exact eq ▸ List.mem_map_of_mem ((shape.1 n).mp hn)

private theorem tagged_home {code : Nat ↪ Nat} {u v : Nat} {c : Color}
    (h : code (key u c) ∈ (scope v).map code) : u = v := by
  obtain ⟨n,hn,eq⟩ := List.mem_map.mp h
  exact scope_disjoint (in_scope u c) (code.injective eq ▸ hn)

private theorem tagged_name {code : Nat ↪ Nat} {v n : Nat} (h : n ∈ (scope v).map code) :
    ∃ c : Color,n = code (key v c) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,rfl⟩ := scope_mem.mp hx
  exact ⟨c,rfl⟩

private theorem exterior_pair_name {code : Nat ↪ Nat} {e : Edge} {c : Color} {l : Literal Nat}
    (h : l ∈ Clause.relabel code (forbid e c)) :
    l.1 = code (key e.1 c) ∨ l.1 = code (key e.2 c) := by
  change l ∈ [(code (key e.1 c),false),(code (key e.2 c),false)] at h
  rcases List.mem_pair.mp h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem exposed_colour_scaffold {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : ColourScaffold code g (MixedComponents.scaffold (Repair.expose s)) := by
  have affScope (e : AffineEquation Nat) (he : e ∈ (Repair.expose s).1) :=
    exposed_affine_scoped good ready reports hit he
  have row_at {e : Edge} (used : e ∈ g.2) (c : Color) :
      Clause.relabel code (forbid e c) ∈ MixedComponents.scaffold (Repair.expose s) := by
    apply List.mem_append_left
    apply assembled_exterior_subset hit
    rw [reports.frame]
    exact List.mem_map_of_mem (outside_used used c)
  constructor
  · intro n hn
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hn)
    rcases List.mem_append.mp hr with ordinary | affine
    · rcases assembled_clause_scope ready reports hit ordinary with ⟨e,used,c,rfl⟩ | ⟨v,hv,h⟩
      · obtain ⟨atLeft,atRight⟩ := good.edges_scoped e used
        rcases exterior_pair_name hl with eq | eq
        · exact ⟨e.1,atLeft,c,eq⟩
        · exact ⟨e.2,atRight,c,eq⟩
      · exact ⟨v,hv,tagged_name (h (n,bit) hl)⟩
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp affine
      obtain ⟨v,hv,local_⟩ := affScope e used
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp hl
      have label : k = n := congrArg Prod.fst eq
      exact ⟨v,hv,tagged_name (local_ (label ▸ hk))⟩
  · intro v hv c d
    obtain ⟨e,used,all⟩ := exposed_full_site good ready reports hit hv
    refine ⟨MixedComponents.rowSupport e,List.mem_append_right _ (List.mem_map_of_mem used),?_,?_⟩
    · exact ⟨true,List.mem_map_of_mem (all (List.mem_map_of_mem (in_scope v c)))⟩
    · exact ⟨true,List.mem_map_of_mem (all (List.mem_map_of_mem (in_scope v d)))⟩
  · intro u v adj c
    rcases (adjacent_iff ..).mp adj with edge | edge
    · exact ⟨_,row_at edge c,⟨false,List.mem_cons_self⟩,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
    · exact ⟨_,row_at edge c,⟨false,List.mem_cons_of_mem _ List.mem_cons_self⟩,⟨false,List.mem_cons_self⟩⟩
  · rintro u v c d ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩
    rcases List.mem_append.mp hr with ordinary | affine
    · rcases assembled_clause_scope ready reports hit ordinary with ⟨e,used,k,rfl⟩ | ⟨w,_,h⟩
      · rcases exterior_pair_name ha with first | first <;> rcases exterior_pair_name hb with second | second
        · exact Or.inl ((key_eq.mp (code.injective first)).1.trans (key_eq.mp (code.injective second)).1.symm)
        · exact Or.inr ((adjacent_iff ..).mpr (Or.inl (by simpa only [(key_eq.mp (code.injective first)).1,
            (key_eq.mp (code.injective second)).1] using used)))
        · exact Or.inr ((adjacent_iff ..).mpr (Or.inr (by simpa only [(key_eq.mp (code.injective first)).1,
            (key_eq.mp (code.injective second)).1] using used)))
        · exact Or.inl ((key_eq.mp (code.injective first)).1.trans (key_eq.mp (code.injective second)).1.symm)
      · exact Or.inl ((tagged_home (h _ ha)).trans (tagged_home (h _ hb)).symm)
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp affine
      obtain ⟨w,_,same⟩ := affScope e used
      obtain ⟨x,hx,eqX⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,eqY⟩ := List.mem_map.mp hb
      have left : x = code (key u c) := congrArg Prod.fst eqX
      have right : y = code (key v d) := congrArg Prod.fst eqY
      exact Or.inl ((tagged_home (same (left ▸ hx))).trans (tagged_home (same (right ▸ hy))).symm)

private theorem local_scaffold_incident {s : State} {ns : Names} {n : Nat}
    (h : n ∈ (MixedComponents.scaffold (MixedComponents.localState s ns)).vars) :
    ∃ x ∈ ns,Together (MixedComponents.scaffold s) n x := by
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp h
  rcases List.mem_append.mp hr with ordinary | affine
  · obtain ⟨old,l,used,hit⟩ := mem_local.mp ordinary
    exact ⟨l.1,hit,r,List.mem_append_left _ old,⟨bit,hl⟩,⟨l.2,used⟩⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp affine
    obtain ⟨old,touch⟩ := List.mem_filter.mp he
    obtain ⟨x,hx,within⟩ := List.any_eq_true.mp touch
    exact ⟨x,List.contains_iff_mem.mp within,_,List.mem_append_right _ (List.mem_map_of_mem old),
      ⟨bit,hl⟩,⟨true,List.mem_map_of_mem hx⟩⟩

private theorem in_region_through {f : CNF Nat} {old : Names} (ho : old ∈ regions f) {n x : Nat}
    (root : n ∈ old) (link : Together f n x) : x ∈ old := by
  obtain ⟨r,hr,⟨a,ha⟩,⟨b,hb⟩⟩ := link
  exact region_closed ho (mem_local.mpr ⟨hr,(n,a),ha,root⟩) hb

theorem pair_peel_sides_le_one {code : Nat ↪ Nat} {g : Graph} {s : State}
    (structure_ : ColourScaffold code g (MixedComponents.scaffold s)) (p : Peel.Pins) :
    (Peel.sides s p).length ≤ 1 := by
  let f := MixedComponents.scaffold s
  let selected := (BinaryTorsoPath.TwoCut.regions (Peel.cut s p)).filter (Peel.joinsBoth s p)
  have hits {b : Names} (hb : b ∈ selected) : ∃ x ∈ b,Together f p.1 x := by
    have joined : Peel.joinsBoth s p b = true := (List.mem_filter.mp hb).2
    have seen : p.1 ∈ (MixedComponents.scaffold (MixedComponents.localState s b)).vars :=
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp joined).1
    exact local_scaffold_incident seen
  have only {a b : Names} (ha : a ∈ selected) (hb : b ∈ selected) : a = b := by
    obtain ⟨x,xa,edgeX⟩ := hits ha
    obtain ⟨y,yb,edgeY⟩ := hits hb
    have pin : p.1 ∈ f.vars := by
      obtain ⟨r,hr,⟨bit,hl⟩,_⟩ := edgeX
      exact CNF.mem_vars.mpr ⟨r,hr,bit,hl⟩
    obtain ⟨old,ho,start⟩ := region_cover pin
    have ho' : old ∈ SharedCutLayout.areas f [] := by
      simpa [SharedCutLayout.areas,SharedCutLayout.query,regions,componentQuery] using ho
    have cuts {ns : Names} (hs : ns ∈ selected) : ns ∈ SharedCutLayout.areas f [p.1,p.2] := by
      rw [PairCut.areas_pair]
      exact (List.mem_filter.mp hs).1
    have yOutside : y ∉ [p.1,p.2] := by
      have sorted : b ∈ Peel.sides s p := List.mem_mergeSort.mpr hb
      have scope := Peel.side_scope sorted
      intro hy
      rcases List.mem_pair.mp hy with left | right
      · exact scope.2.1 (left ▸ yb)
      · exact scope.2.2.1 (right ▸ yb)
    have inA := (cut_area_exact structure_ (held := [p.1,p.2]) (by simp) (cuts ha) ho' xa
      (in_region_through ho start edgeX) y).mpr ⟨in_region_through ho start edgeY,yOutside⟩
    exact Blocks.overlap_equal (Incidence.catalogue_ready _) (Incidence.discover_mem.mp (cuts ha))
      (Incidence.discover_mem.mp (cuts hb)) inA yb
  change (selected.mergeSort _).length ≤ 1
  rw [List.length_mergeSort]
  by_cases empty : selected = []
  · simp [empty]
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    have unique : selected.Nodup := (Incidence.discover_nodup (BinaryTorsoPath.TwoCut.hidden (Peel.cut s p))).filter _
    exact unique.length_le_of_subset (l₂ := [a]) (fun x hx => List.mem_singleton.mpr (only hx ha))

theorem colour_pair_peel_none {code : Nat ↪ Nat} {g : Graph} {s : State}
    (structure_ : ColourScaffold code g (MixedComponents.scaffold s)) (k : Nat) : Peel.pick k s = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p _
  have size := pair_peel_sides_le_one structure_ p
  have scarce : ¬ 2 ≤ (Peel.sides s p).length := by omega
  simp only [Peel.around,ite_eq_right scarce]

theorem colour_pair_reduction_fixed {code : Nat ↪ Nat} {g : Graph} {s : State}
    (structure_ : ColourScaffold code g (MixedComponents.scaffold s)) (k : Nat) :
    Peel.reduceForSolve k s = s := by
  have still (p : State × Bool) (same : p.1 = s) : (Peel.solveTick k p).1 = s := by
    rcases Peel.solve_tick_moves k p with fixed | moved
    · exact fixed.trans same
    · rw [moved,same,Peel.step,colour_pair_peel_none structure_ k,Option.elim_none]
  have iterate (n : Nat) : (((Peel.solveTick k)^[n]) (s,false)).1 = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact still _ ih
  exact iterate _

theorem unconditioned_pair_peel_bypass {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) (k : Nat) :
    Entry.MixedSolver.attempt k s = MixedComponents.solveDirect k (Repair.expose s) := by
  change MixedComponents.solveDirect k (Peel.reduceForSolve k (Repair.expose s)) = _
  rw [colour_pair_reduction_fixed (exposed_colour_scaffold good ready reports hit)]

private theorem region_names {f : CNF Nat} {ns : Names} (seen : ns ∈ regions f) : ns ⊆ f.distinctVars :=
  fun _ hn => (Blocks.mem_active.mp (Blocks.block_scope (Incidence.discover_mem.mp seen) hn)).1

theorem exposed_component_has_one_scope {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) {s : State}
    (hit : Entry.assemble (Components.piece batch ns) = some s) :
    ∃ area,MixedComponents.scopes (Repair.expose s) = [area] ∧ ∀ n,n ∈ area ↔ n ∈ ns := by
  let f := Components.scaffold batch
  let p := componentGraph code g ns
  let out := MixedComponents.scaffold (Repair.expose s)
  have source := scaffold_colour_data good ready reports
  have subFrame : Frame p := component_graph_frame good source part
  have subData := component_reports good ready reports part
  have extLive : batch.1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [reports.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,_,c,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have subReady := Components.piece_ready ready extLive (List.mem_cons_of_mem [] part)
  have target : ColourScaffold code p out := exposed_colour_scaffold subFrame subReady subData hit
  have inPiece {v : Nat} (hv : v ∈ g.1) (c : Color) : code (key v c) ∈ ns ↔ v ∈ p.1 := by
    change code (key v c) ∈ ns ↔ v ∈ g.1.filter (fun w => ns.contains (code (key w 0)))
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h => ⟨hv,in_region_through part h (source.within v hv c 0)⟩,fun ⟨_,h⟩ =>
      in_region_through part h (source.within v hv 0 c)⟩
  have withinOld {n : Nat} (h : n ∈ out.distinctVars) : n ∈ ns := by
    obtain ⟨v,hv,c,rfl⟩ := target.names n h
    have orig : v ∈ g.1 := (List.mem_filter.mp hv).1
    exact (inPiece orig c).mpr hv
  have keepEdge {u v : Nat} (hu : u ∈ p.1) (hv : v ∈ p.1) (linked : adjacent g u v = true) :
      adjacent p u v = true := by
    have left := (List.mem_filter.mp hu).2
    have right := (List.mem_filter.mp hv).2
    apply (adjacent_iff ..).mpr
    rcases (adjacent_iff ..).mp linked with orientation | orientation
    · exact Or.inl (List.mem_filter.mpr ⟨orientation,left⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨orientation,right⟩)
  obtain ⟨root,active,named⟩ := Blocks.block_cases (Incidence.discover_mem.mp part)
  have atRoot : root ∈ ns := named ▸ Incidence.seed_hit active
  have inOut : root ∈ out.vars := by
    obtain ⟨v,hv,c,equal⟩ := source.names root (region_names part atRoot)
    have picked := (inPiece hv c).mp (equal ▸ atRoot)
    obtain ⟨r,hr,⟨b,hl⟩,_⟩ := target.within v picked c c
    exact equal.symm ▸ CNF.mem_vars.mpr ⟨r,hr,b,hl⟩
  obtain ⟨area,ha,rootIn⟩ := region_cover inOut
  have toOld : area ⊆ ns := fun _ h => withinOld (region_names ha h)
  have lift {n : Nat} (path : Relation.ReflTransGen (Incidence.hop (componentQuery f)) root n) : n ∈ area := by
    induction path with
    | refl => exact rootIn
    | @tail y z _ linked ih =>
      have hy := toOld ih
      have hz := in_region_through part hy linked.2
      obtain ⟨v,hv,c,rfl⟩ := source.names y (region_names part hy)
      obtain ⟨w,hw,d,rfl⟩ := source.names z (region_names part hz)
      have wLive := (inPiece hw d).mp hz
      rcases source.step linked.2 with rfl | adj
      · exact in_region_through ha ih (target.within v wLive c d)
      · have vLive := (inPiece hv c).mp hy
        have inter := in_region_through ha ih (target.cross v w (keepEdge vLive wLive adj) c)
        exact in_region_through ha inter (target.within w wLive c d)
  have toNew : ns ⊆ area := fun _ h => lift (Incidence.block_walk active named h)
  have equal {b : Names} (hb : b ∈ regions out) : b = area := by
    obtain ⟨x,hx,rfl⟩ := Blocks.block_cases (Incidence.discover_mem.mp hb)
    have inB := Incidence.seed_hit hx
    exact region_agree hb ha inB (toNew (withinOld (region_names hb inB)))
  refine ⟨area,?_,fun n => ⟨fun h => toOld h,fun h => toNew h⟩⟩
  change regions out = [area]
  cases eq : regions out with
  | nil => exact (List.not_mem_nil (eq ▸ ha)).elim
  | cons b tail =>
    have head := equal (eq.symm ▸ List.mem_cons_self)
    subst b
    have nd : (area :: tail).Nodup := eq ▸ Incidence.discover_nodup (componentQuery out)
    have empty : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb =>
      (List.nodup_cons.mp nd).1 ((equal (eq.symm ▸ List.mem_cons_of_mem _ hb)) ▸ hb))
    simp [empty]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
