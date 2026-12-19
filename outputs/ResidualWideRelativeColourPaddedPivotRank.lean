import ResidualWideRelativeColourPivotRank

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Ready)
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_closed)
open TwoTerminal (mem_local)

set_option maxHeartbeats 1250000

private def rootLeaf (r : Nat) : Nat := copy r true 0

private theorem copy_root (r : Nat) (leaf : Bool) (c : Color) : copy r leaf c / 6 = r := by
  cases leaf <;> simp [copy] <;> omega

private theorem side_copy {r : Nat} {b : Bool} {v : Nat} (h : v ∈ side r b) :
    ∃ c : Color,v = copy r b c := by
  obtain ⟨c,_,eq⟩ := List.mem_map.mp h
  exact ⟨c,eq.symm⟩

private theorem padded_copy {g : Graph} {v : Nat} (h : v ∈ (padded g).1) :
    ∃ r ∈ roots g,∃ b c,v = copy r b c := by
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨c,hc⟩ := side_copy h
    exact ⟨r,hr,false,c,hc⟩
  · obtain ⟨c,hc⟩ := side_copy h
    exact ⟨r,hr,true,c,hc⟩

private theorem leaf_neighbours_at_root {g : Graph} {r x : Nat}
    (a : adjacent (padded g) (rootLeaf r) x = true) : x / 6 = r := by
  have edge {e : Edge} (used : e ∈ (padded g).2) (touch : e.1 = rootLeaf r ∨ e.2 = rootLeaf r) :
      e.1 / 6 = r ∧ e.2 / 6 = r := by
    rcases List.mem_append.mp used with p | q
    · obtain ⟨u,_,h⟩ := List.mem_flatMap.mp p
      obtain ⟨v,hv,j⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp j
      obtain ⟨c,rfl⟩ := side_copy hv
      obtain ⟨d,rfl⟩ := side_copy hw
      rcases touch with left | right
      · exact (Bool.false_ne_true (copy_eq.mp left).2.1).elim
      · simp [copy_root,(copy_eq.mp right).1]
    · obtain ⟨e,_,h⟩ := List.mem_flatMap.mp q
      obtain ⟨v,hv,j⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp j
      obtain ⟨c,rfl⟩ := side_copy hv
      obtain ⟨d,rfl⟩ := side_copy hw
      rcases touch with h | h <;> exact (Bool.false_ne_true (copy_eq.mp h).2.1).elim
  rcases ColourApexFold.adjacent_iff.mp a with h | h
  · exact (edge h (Or.inl rfl)).2
  · exact (edge h (Or.inr rfl)).1

private theorem within_component {code : Nat ↪ Nat} {g : Graph} {ns : Names} {v : Nat} :
    v ∈ (componentGraph code g ns).1 ↔ v ∈ g.1 ∧ code (key v 0) ∈ ns := by
  simp [componentGraph]

private theorem component_contains_leaf {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code (padded g) f) (part : ns ∈ regions f) {v : Nat}
    (hv : v ∈ (componentGraph code (padded g) ns).1) :
    rootLeaf (v / 6) ∈ (componentGraph code (padded g) ns).1 := by
  obtain ⟨outer,inner⟩ := within_component.mp hv
  obtain ⟨r,hr,b,c,rfl⟩ := padded_copy outer
  rw [copy_root]
  refine within_component.mpr ⟨vertex_mem hr true 0,?_⟩
  have follow {u w : Nat} (known : code (key u 0) ∈ ns) (h : adjacent (padded g) u w = true) :
      code (key w 0) ∈ ns := by
    obtain ⟨row,used,⟨a,ha⟩,⟨_,hb⟩⟩ := shape.cross u w h 0
    exact region_closed part (mem_local.mpr ⟨used,(code (key u 0),a),ha,known⟩) hb
  cases b
  · exact follow inner (ColourApexFold.adjacent_iff.mpr (Or.inl (private_used hr c 0)))
  · have center := follow inner (w := copy r false 0)
      (ColourApexFold.adjacent_iff.mpr (Or.inr (private_used hr 0 c)))
    exact follow center (ColourApexFold.adjacent_iff.mpr (Or.inl (private_used hr 0 0)))

private theorem leaf_cover_bound {vertices kept : Names} (distinct : vertices.Nodup) (x : Nat)
    (leaf : ∀ v ∈ vertices,v / 6 ≠ x / 6 → rootLeaf (v / 6) ∈ kept) :
    vertices.length ≤ 6 * (kept.length + 1) := by
  let candidates := insert (rootLeaf (x / 6)) kept.toFinset
  let expand (p : Nat × Nat) := 6 * (p.1 / 6) + p.2
  have subset : vertices.toFinset ⊆ (candidates ×ˢ Finset.range 6).image expand := by
    intro v hv
    have vertex : v ∈ vertices := List.mem_toFinset.mp hv
    refine Finset.mem_image.mpr ⟨(rootLeaf (v / 6),v % 6),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · by_cases h : v / 6 = x / 6
      · exact Finset.mem_insert.mpr (Or.inl (congrArg rootLeaf h))
      · exact Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (leaf v vertex h)))
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · simp only [expand,rootLeaf,copy_root]
      omega
  have counted := List.toFinset_card_le kept
  have cards := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup distinct,Finset.card_product,Finset.card_range] at cards
  have le := Finset.card_insert_le (rootLeaf (x / 6)) kept.toFinset
  change candidates.card ≤ kept.toFinset.card + 1 at le
  omega

theorem padded_component_unaffected_lower {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (shape : ColourScaffold code (padded g) f) (part : ns ∈ regions f) (unique : (padded g).1.Nodup)
    (x : Nat) (value : Bool) :
    let body := componentGraph code (padded g) ns
    body.1.length ≤ 6 * ((unaffected body x value).length + 1) := by
  let body := componentGraph code (padded g) ns
  have distinct : body.1.Nodup := unique.filter _
  apply leaf_cover_bound distinct x
  intro v vertex different
  have leaf := component_contains_leaf shape part vertex
  have off : rootLeaf (v / 6) ≠ x := by
    intro eq
    apply different
    exact (copy_root (v / 6) true 0).symm.trans (congrArg (· / 6) eq)
  have noEdge : adjacent body (rootLeaf (v / 6)) x = false := by
    apply Bool.eq_false_iff.mpr
    intro edge
    have old : adjacent (padded g) (rootLeaf (v / 6)) x = true := by
      rcases ColourApexFold.adjacent_iff.mp edge with direct | reverse
      · exact ColourApexFold.adjacent_iff.mpr (.inl (List.mem_filter.mp direct).1)
      · exact ColourApexFold.adjacent_iff.mpr (.inr (List.mem_filter.mp reverse).1)
    exact different (leaf_neighbours_at_root old).symm
  exact mem_unaffected.mpr ⟨leaf,off,Or.inr noEdge⟩

private theorem colour_pivot_names {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (report : ReportsAt code g batch) {n : Nat}
    (used : n ∈ SharedPivot.names batch) : ∃ x ∈ g.1,∃ i : Color,n = pivotKey code x i := by
  have shape := scaffold_colour_data good ready report
  apply shape.names n
  apply CNF.mem_distinctVars.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp used) with base | inside
  · obtain ⟨row,hr,b,hn⟩ := CNF.mem_vars.mp base
    exact CNF.mem_vars.mpr ⟨row,List.mem_append_left _ hr,b,hn⟩
  · obtain ⟨r,hr,hn⟩ := List.mem_flatMap.mp inside
    exact CNF.mem_vars.mpr ⟨Components.shape r.1,List.mem_append_right _ (List.mem_map_of_mem hr),true,
      List.mem_map_of_mem hn⟩

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_both_pivot_branches_over_budget (f : CNF Nat) {k : Nat} (large : 6 * (k + 1) < f.numVars) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),∃ p,
      let piece := Components.piece (observedRaw f) ns
      SharedPivot.pick piece = some p ∧ SharedPivot.decide k piece = SharedPivot.fromPair k p ∧
      AffineRelativeBasis.solveBudget k p.1 = none ∧
      AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project p.1)) = none ∧
      AffineRelativeBasis.solveBudget k p.2 = none ∧
      AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project p.2)) = none := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have report := raw_collected_reports good hit
  obtain ⟨ns,part,size⟩ := observed_has_large_component f
  let piece := Components.piece (observedRaw f) ns
  let body := componentGraph visibleNames (attackGraph f) ns
  have shape := scaffold_colour_data good ready report
  have frame := component_graph_frame good shape part
  have detail := component_reports good ready report part
  have outside : (observedRaw f).1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [report.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨_,_,_,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have pieceReady := Components.piece_ready ready outside (List.mem_cons_of_mem [] part)
  obtain ⟨s,assembled,_,_⟩ := component_assembly_rank good ready report part
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ frame.nonempty
  have hasKey : visibleNames (key v 0) ∈ SharedPivot.names piece := by
    apply List.mem_dedup.mpr
    apply List.mem_append_left
    rw [detail.frame,CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior frame hv 0))
  have canPick := (SharedPivot.pick_domain piece).mpr ⟨_,hasKey,
    SharedPivot.assemble_phase_total pieceReady (by simp [assembled]) _⟩
  obtain ⟨p,picked⟩ := Option.isSome_iff_exists.mp canPick
  obtain ⟨n,used,forPivot⟩ := List.exists_of_findSome?_eq_some picked
  obtain ⟨x,hx,i,rfl⟩ := colour_pivot_names frame pieceReady detail used
  obtain ⟨left,right⟩ := SharedPivot.forPivot_data forPivot
  have paddedBound (value : Bool) : body.1.length ≤ 6 * ((unaffected body x value).length + 1) :=
    padded_component_unaffected_lower shape part good.vertices_unique x value
  have enough (value : Bool) : k < (unaffected body x value).length := by
    have bound := paddedBound value
    change f.numVars ≤ body.1.length at size
    omega
  obtain ⟨first,firstCompressed⟩ := assembled_pivot_budget_rejects frame pieceReady detail hx i false left (enough false)
  obtain ⟨second,secondCompressed⟩ := assembled_pivot_budget_rejects frame pieceReady detail hx i true right (enough true)
  have baseline : SharedPivot.solveBranch k s = none := by
    apply unconditioned_component_branch_none good ready report part assembled
    · omega
    · omega
  have actual : SharedPivot.decide k piece = SharedPivot.fromPair k p := by
    have start : Entry.assemble piece = some s := assembled
    simp only [SharedPivot.decide,start,Option.bind_some,baseline,Option.orElse_none,picked]
  exact ⟨ns,part,p,picked,actual,first,firstCompressed,second,secondCompressed⟩

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
