import ResidualWideRelativeColourPivotCut

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent adjacent_symm)
open Entry.Exterior (Batch Ready)
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_closed)
open TwoTerminal (mem_local)

set_option maxHeartbeats 1350000

private theorem in_side {r w : Nat} {b d : Bool} {c : Color} : copy r b c ∈ side w d ↔ r = w ∧ b = d := by
  constructor
  · intro used
    obtain ⟨a,_,eq⟩ := List.mem_map.mp used
    have same := copy_eq.mp eq.symm
    exact ⟨same.1,same.2.1⟩
  · rintro ⟨rfl,rfl⟩
    exact List.mem_map_of_mem (List.mem_finRange c)

private theorem in_links {xs ys : Names} {x y : Nat} : (x,y) ∈ links xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  constructor
  · intro used
    obtain ⟨a,ha,outer⟩ := List.mem_flatMap.mp used
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp outer
    cases eq
    exact ⟨ha,hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map_of_mem hy⟩

theorem padded_copy_neighbours (g : Graph) (r : Nat) (leaf : Bool) (c d : Color) (v : Nat) :
    adjacent (padded g) (copy r leaf c) v = adjacent (padded g) (copy r leaf d) v := by
  apply Bool.eq_iff_iff.mpr
  simp only [ColourApexFold.adjacent_iff,padded,List.mem_append,List.mem_flatMap,privateEdges,publicEdges,in_links,in_side]

private theorem padded_site {g : Graph} {n : Nat} (live : n ∈ (padded g).1) :
    ∃ r ∈ roots g,∃ leaf c,n = copy r leaf c := by
  obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp (List.mem_dedup.mp live)
  rcases List.mem_append.mp inside with left | right
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp left
    exact ⟨r,hr,false,c,rfl⟩
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp right
    exact ⟨r,hr,true,c,rfl⟩

theorem padded_pivot_twin {g : Graph} {x : Nat} (live : x ∈ (padded g).1) : Nonempty (PivotTwin (padded g) x) := by
  obtain ⟨r,hr,b,c,rfl⟩ := padded_site live
  let d : Color := if c = 0 then 1 else 0
  have other : d ≠ c := by
    by_cases eq : c = 0
    · subst c
      decide
    · simpa [d,eq] using Ne.symm eq
  exact ⟨⟨copy r b d,vertex_mem hr b d,fun eq => other (copy_eq.mp eq).2.2,padded_copy_neighbours g r b d c⟩⟩

private theorem component_vertex_data {code : Nat ↪ Nat} {g : Graph} {ns : Names} {v : Nat} :
    v ∈ (componentGraph code g ns).1 ↔ v ∈ g.1 ∧ code (key v 0) ∈ ns := by
  simp [componentGraph]

private theorem component_follows {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code g f) (part : ns ∈ regions f) {u v : Nat}
    (start : code (key u 0) ∈ ns) (edge : adjacent g u v = true) : code (key v 0) ∈ ns := by
  obtain ⟨row,hr,⟨a,ha⟩,⟨_,hb⟩⟩ := shape.cross u v edge 0
  exact region_closed part (mem_local.mpr ⟨hr,(code (key u 0),a),ha,start⟩) hb

theorem component_preserves_neighbours {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code g f) (part : ns ∈ regions f) {u v : Nat}
    (inside : u ∈ (componentGraph code g ns).1) : adjacent (componentGraph code g ns) u v = adjacent g u v := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    rcases ColourApexFold.adjacent_iff.mp edge with a | b
    · exact ColourApexFold.adjacent_iff.mpr (.inl (List.mem_filter.mp a).1)
    · exact ColourApexFold.adjacent_iff.mpr (.inr (List.mem_filter.mp b).1)
  · intro edge
    have start := (component_vertex_data.mp inside).2
    have next := component_follows shape part start edge
    rcases ColourApexFold.adjacent_iff.mp edge with a | b
    · exact ColourApexFold.adjacent_iff.mpr (.inl (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr start⟩))
    · exact ColourApexFold.adjacent_iff.mpr (.inr (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr next⟩))

theorem padded_component_pivot_twin {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (good : Frame (padded g)) (shape : ColourScaffold code (padded g) f) (part : ns ∈ regions f) {x : Nat}
    (live : x ∈ (componentGraph code (padded g) ns).1) : Nonempty (PivotTwin (componentGraph code (padded g) ns) x) := by
  obtain ⟨source,start⟩ := component_vertex_data.mp live
  obtain ⟨r,hr,b,c,rfl⟩ := padded_site source
  let d : Color := if c = 0 then 1 else 0
  have other : d ≠ c := by
    by_cases eq : c = 0
    · subst c
      decide
    · simpa [d,eq] using Ne.symm eq
  let y := copy r b d
  have outer : y ∈ (padded g).1 := vertex_mem hr b d
  obtain ⟨v,_,_,_,_,_,_,_,_,edge,_,_⟩ := good.neighbors _ source
  have join : adjacent (padded g) y v = true := (padded_copy_neighbours g r b c d v) ▸ edge
  have seed := component_follows shape part start edge
  have inner := component_follows shape part seed ((adjacent_symm (padded g) y v) ▸ join)
  have inPiece : y ∈ (componentGraph code (padded g) ns).1 := component_vertex_data.mpr ⟨outer,inner⟩
  refine ⟨⟨y,inPiece,fun eq => other (copy_eq.mp eq).2.2,fun v => ?_⟩⟩
  rw [component_preserves_neighbours shape part inPiece,component_preserves_neighbours shape part live]
  exact padded_copy_neighbours g r b d c v

theorem pivot_names_are_vertices {code : Nat ↪ Nat} {g : Graph} {batch : Batch} (good : Frame g)
    (ready : Ready batch) (report : ReportsAt code g batch) {n : Nat} (used : n ∈ SharedPivot.names batch) :
    ∃ x ∈ g.1,∃ i : Color,n = pivotKey code x i := by
  apply (scaffold_colour_data good ready report).names n
  apply CNF.mem_distinctVars.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp used) with base | inside
  · obtain ⟨row,hr,b,hn⟩ := CNF.mem_vars.mp base
    exact CNF.mem_vars.mpr ⟨row,List.mem_append_left _ hr,b,hn⟩
  · obtain ⟨r,hr,hn⟩ := List.mem_flatMap.mp inside
    exact CNF.mem_vars.mpr ⟨Components.shape r.1,List.mem_append_right _ (List.mem_map_of_mem hr),true,
      List.mem_map_of_mem hn⟩

theorem padded_component_selected_phases {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame (padded g)) (ready : Ready batch) (reports : ReportsAt code (padded g) batch) {ns : Names}
    (part : ns ∈ regions (Components.scaffold batch)) {p : SharedPivot.Pair}
    (selected : SharedPivot.pick (Components.piece batch ns) = some p) :
    let body := componentGraph code (padded g) ns
    let piece := Components.piece batch ns
    ∃ x ∈ body.1,∃ i : Color,Frame body ∧ Ready piece ∧ ReportsAt code body piece ∧ VertexConnected body ∧
      Nonempty (PivotTwin body x) ∧ ∀ value,
        Entry.assemble (SharedPivot.phase piece (pivotKey code x i) value) = some (if value then p.2 else p.1) := by
  have shape := scaffold_colour_data good ready reports
  have frame := component_graph_frame good shape part
  have detail := component_reports good ready reports part
  have exteriorLive : batch.1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [reports.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨_,_,_,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have pieceReady := Components.piece_ready ready exteriorLive (List.mem_cons_of_mem [] part)
  obtain ⟨s,assembled,_,_⟩ := component_assembly_rank good ready reports part
  obtain ⟨_,oldScope,_⟩ := exposed_component_has_one_scope good ready reports part assembled
  have connected := vertex_connected_of_one_region (exposed_colour_scaffold frame pieceReady detail assembled) oldScope
  obtain ⟨n,used,wrote⟩ := List.exists_of_findSome?_eq_some selected
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices frame pieceReady detail used
  refine ⟨x,hx,i,frame,pieceReady,detail,connected,padded_component_pivot_twin good shape part hx,?_⟩
  intro value
  cases value
  · exact (SharedPivot.forPivot_data wrote).1
  · exact (SharedPivot.forPivot_data wrote).2

theorem padded_component_pivot_branch_bypasses_pair_peel {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame (padded g)) (ready : Ready batch) (reports : ReportsAt code (padded g) batch) {ns : Names}
    (part : ns ∈ regions (Components.scaffold batch)) {p : SharedPivot.Pair}
    (selected : SharedPivot.pick (Components.piece batch ns) = some p) (k : Nat) (value : Bool) :
    let branch := if value then p.2 else p.1
    Peel.reduceForSolve k (Repair.expose branch) = Repair.expose branch ∧
      Entry.MixedSolver.attempt k branch = MixedComponents.solveDirect k (Repair.expose branch) ∧
      ∃ area,MixedComponents.scopes (Repair.expose branch) = [area] := by
  obtain ⟨x,hx,i,frame,pieceReady,detail,connected,⟨twin⟩,phases⟩ :=
    padded_component_selected_phases good ready reports part selected
  obtain ⟨still,equivalent⟩ := pivot_phase_pair_peel_bypass frame pieceReady detail hx connected twin (phases value) k
  exact ⟨still,equivalent,pivot_phase_single_scope frame pieceReady detail hx connected twin (phases value)⟩

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_pivot_branch_bypasses_pair_peel (f : CNF Nat) {ns : Names}
    (part : ns ∈ regions (Components.scaffold (observedRaw f))) {p : SharedPivot.Pair}
    (selected : SharedPivot.pick (Components.piece (observedRaw f) ns) = some p) (k : Nat) (value : Bool) :
    let branch := if value then p.2 else p.1
    Peel.reduceForSolve k (Repair.expose branch) = Repair.expose branch ∧
      Entry.MixedSolver.attempt k branch = MixedComponents.solveDirect k (Repair.expose branch) ∧
      ∃ area,MixedComponents.scopes (Repair.expose branch) = [area] := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  exact padded_component_pivot_branch_bypasses_pair_peel good (LocalRank.Tables.collect_spec hit).1
    (raw_collected_reports good hit) part selected k value

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
