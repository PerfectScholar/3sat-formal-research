import ResidualWideRelativeColourPaddedPivotCut

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open Entry.Exterior (Batch Ready)
open SharedPivot (phase pivotReport)
open SharedPivot.Condition (keep)
open AffineAbsorption (State)
open PhaseJoin
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open TwoTerminal (mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions region_cover)

set_option maxHeartbeats 1450000

private theorem pivot_phase_no_empty {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    {i : Color} {value : Bool} {s : State}
    (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) : [] ∉ s.2 := by
  intro dead
  obtain ⟨_,rfl⟩ := assemble_parts hit
  rcases List.mem_append.mp dead with outside | local_
  · rw [SharedPivot.phase_to_restriction ready] at outside
    change [] ∈ batch.1.restrict (pivotKey code x i) value at outside
    obtain ⟨old,seen,_,empty⟩ := CNF.mem_restrict.mp outside
    rw [reports.frame] at seen
    obtain ⟨raw,prior,rfl⟩ := List.mem_map.mp seen
    obtain ⟨e,edge,c,rfl⟩ := outside_data prior
    have different : code (key e.1 c) ≠ code (key e.2 c) :=
      fun eq => good.loopless e edge (key_eq.mp (code.injective eq)).1
    change ([(code (key e.1 c),false),(code (key e.2 c),false)] : Clause Nat).filter
      (· ≠ (pivotKey code x i,!value)) = [] at empty
    by_cases h : code (key e.1 c) = pivotKey code x i
    · have off : code (key e.2 c) ≠ pivotKey code x i := fun eq => different (h.trans eq.symm)
      simp [off] at empty
    · simp [h] at empty
  · obtain ⟨part,listed,empty⟩ := List.mem_flatMap.mp local_
    obtain ⟨t,ht,wrote⟩ := List.mem_filterMap.mp listed
    rw [SharedPivot.pivot_reports_are_mapped ready] at ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨v,_,names,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    obtain ⟨_,_,_,pivot⟩ := reports.covers x hx
    obtain ⟨c,off⟩ : ∃ c : Color,c ≠ i := by
      by_cases eq : (0 : Color) = i
      · exact ⟨1,by rw [← eq]; decide⟩
      · exact ⟨0,eq⟩
    have survives : ∃ j : Color,PivotAllows g x i value v j := by
      by_cases eq : v = x
      · subst v
        cases value
        · exact ⟨c,pivot_allows_same.mpr (by simp [Ne.symm off])⟩
        · exact ⟨i,pivot_allows_same.mpr (by simp)⟩
      · exact ⟨c,⟨fun h => (eq h).elim,fun _ _ _ => off⟩⟩
    obtain ⟨j,allowed⟩ := survives
    have yes := (pivot_positive_exact good ready reports hr shape pivot.1 i value _).mpr ⟨j,allowed,rfl⟩
    have fact := (WideRelativeCompletion.compile_fits wrote).2.2.1 _ (List.mem_map_of_mem (f := Entry.word) yes)
    have fits := (WideRelativeCompletion.check_exact ..).mp fact
    have no := (CNF.eval_eq_true_iff ..).mp fits.2 [] empty
    simp at no

private theorem one_scope_keeps_state {s : State} {area : Names} (only : MixedComponents.scopes s = [area])
    (nonempty : [] ∉ s.2) (support : ∀ e ∈ s.1,e.vars ≠ []) : MixedComponents.localState s area = s := by
  have all {n : Nat} (hn : n ∈ (MixedComponents.scaffold s).vars) : n ∈ area := by
    obtain ⟨b,used,inside⟩ := region_cover hn
    change b ∈ MixedComponents.scopes s at used
    rw [only] at used
    exact List.mem_singleton.mp used ▸ inside
  apply Prod.ext
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (support e he)
    exact List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr (all (CNF.mem_vars.mpr
      ⟨MixedComponents.rowSupport e,List.mem_append_right _ (List.mem_map_of_mem he),true,List.mem_map_of_mem hv⟩))⟩
  · apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (fun nil => nonempty (nil ▸ hr))
    exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (all (CNF.mem_vars.mpr
      ⟨r,List.mem_append_left _ hr,l.2,hl⟩))⟩

theorem project_preserves_visible (s : State) (retained : XORSAT.labels s.1 ⊆ s.2.vars) (a : Nat → Bool) :
    (AffineRelativeBasis.project s).1.Holds a ↔ s.1.Holds a := by
  have hidden : AffineAbsorption.hidden (s,[]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    have live := retained hy
    simp [live]
  change (AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))).Holds a ↔ _
  rw [hidden,AffineRows.project_exact]
  exact ⟨fun ⟨w,same,fit⟩ => (funext fun n => same n List.not_mem_nil) ▸ fit,fun fit => ⟨a,fun _ _ => rfl,fit⟩⟩

theorem slice_packets_none {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {s : State} {k : Nat}
    (unique : vertices.Nodup) (slice : ParitySlice code vertices base s.1) (rank : k < vertices.length)
    (tiny : 6 < vertices.length) : Packets.solvePreparedPackets k s = none := by
  have tooWide := rank.trans_le (parity_slice_rank unique slice)
  have tooMany := tiny.trans_le (parity_slice_labels_lower unique slice)
  have no : AffineRelativeBasis.solveBudget k s = none := by
    cases h : AffineRelativeBasis.solveBudget k s with
    | none => rfl
    | some _ => exact (Nat.not_le_of_lt tooWide ((AffineRelativeBasis.solveBudget_domain k s).mp (by simp [h])).1).elim
  simp [Packets.solvePreparedPackets,Packets.solveSmall,Nat.not_le_of_lt tooMany,no]

theorem pivot_phase_declines {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x k : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1)
    (connected : VertexConnected g) (twin : PivotTwin g x)
    {i : Color} {value : Bool} {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s)
    (rank : k < (unaffected g x value).length) (tiny : 6 < (unaffected g x value).length) :
    SharedPivot.solveBranch k s = none := by
  let out := Repair.expose s
  let vertices := unaffected g x value
  have unique : vertices.Nodup := good.vertices_unique.filter _
  obtain ⟨_,sourceSlice,_⟩ := assembled_pivot_slice good ready reports hx i value hit
  obtain ⟨base,slice⟩ := assembled_pivot_project_slice good ready reports hx i value hit
  have outSlice : ParitySlice code vertices base out.1 := slice
  have retained : XORSAT.labels out.1 ⊆ out.2.vars := by
    intro n hn
    obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hn
    apply phase_labels_in_binary good ready reports hit
    exact (AffineRows.project_board s.1 (AffineAbsorption.hidden (s,[])) e he).subset used
  have projectSlice : ParitySlice code vertices base (AffineRelativeBasis.project out).1 :=
    fun a => (project_preserves_visible out retained _).trans (outSlice a)
  have init := slice_packets_none unique outSlice rank tiny
  have compressed := slice_packets_none unique (separate_preserves_slice projectSlice) rank tiny
  have block : MixedComponents.solveBlock k out = none := by
    rw [MixedComponents.solveBlock,init,Option.orElse_none]
    exact compressed
  have ordinary : [] ∉ out.2 := pivot_phase_no_empty good ready reports hx (s := s) hit
  have noConstant (e : AffineEquation Nat) (he : e ∈ out.1) : e.vars ≠ [] := by
    intro empty
    obtain ⟨w,_,good_,_,_⟩ := parity_flip_witness code vertices x
    have fits := (outSlice w).mpr good_ e he
    change e ∈ AffineRows.project s.1 (AffineAbsorption.hidden (s,[])) at he
    rw [phase_project_no_hidden good ready reports hit] at he
    change e ∈ AffineRows.normalize (XORSAT.labels s.1) s.1 at he
    have nontrivial := (List.mem_filter.mp (List.mem_dedup.mp he)).2
    simp only [AffineRows.nontrivial,empty,List.isEmpty_nil,Bool.not_true,Bool.false_or] at nontrivial
    simp [AffineEquation.Holds,empty,nontrivial,Bool.zero_eq_false] at fits
  have consistent : MixedComponents.inconsistent out = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have options : out.2.contains [] = true ∨ out.1.any MixedComponents.impossibleRow = true := by
      simpa only [MixedComponents.inconsistent,Bool.or_eq_true] using bad
    rcases options with a | a
    · exact ordinary (List.contains_iff_mem.mp a)
    · obtain ⟨e,he,stop⟩ := List.any_eq_true.mp a
      exact noConstant e he (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp stop).1)
  obtain ⟨area,one⟩ := pivot_phase_single_scope good ready reports hx connected twin hit
  have whole := one_scope_keeps_state one ordinary noConstant
  have bypass := (pivot_phase_pair_peel_bypass good ready reports hx connected twin hit k).2
  have bound : vertices.length ≤ (SharedPivot.summaryNames s).length := by
    apply (parity_slice_labels_lower unique sourceSlice).trans
    apply (XORSAT.nodup_labels s.1).length_le_of_subset
    exact fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h)
  have noTiny : SharedPivot.solveTiny s = none := by simp [SharedPivot.solveTiny,Nat.not_le_of_lt (tiny.trans_le bound)]
  have someSites : vertices ≠ [] := by
    intro h
    change 6 < vertices.length at tiny
    simp [h] at tiny
  obtain ⟨e,he,wide⟩ := parity_slice_has_wide someSites sourceSlice
  have notNarrow : SharedPivot.solveNarrow s = none := by
    have no : s.1.all SharedPivot.Narrow.narrowRow = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      exact Nat.not_le_of_lt wide (of_decide_eq_true (List.all_eq_true.mp all e he))
    simp [SharedPivot.solveNarrow,no]
  rw [SharedPivot.solveBranch,noTiny,notNarrow,Option.orElse_none,Option.orElse_none,bypass]
  change MixedComponents.run (MixedComponents.solveBlock k) out = none
  change MixedComponents.scopes out = [area] at one
  change MixedComponents.localState out area = out at whole
  simp only [MixedComponents.run,consistent,Bool.false_eq_true,ite_false,one,List.map_cons,List.map_nil,whole,block]
  rfl

theorem padded_component_pivot_branch_declines {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame (padded g)) (ready : Ready batch) (reports : ReportsAt code (padded g) batch) {ns : Names}
    (part : ns ∈ regions (Components.scaffold batch)) {p : SharedPivot.Pair}
    (selected : SharedPivot.pick (Components.piece batch ns) = some p) {k : Nat}
    (large : 6 * (max k 6 + 1) < (componentGraph code (padded g) ns).1.length) (value : Bool) :
    SharedPivot.solveBranch k (if value then p.2 else p.1) = none := by
  obtain ⟨x,hx,i,frame,pieceReady,detail,connected,⟨twin⟩,phases⟩ :=
    padded_component_selected_phases good ready reports part selected
  have many := padded_component_unaffected_lower (scaffold_colour_data good ready reports) part good.vertices_unique x value
  let body := componentGraph code (padded g) ns
  have enough : max k 6 < (unaffected body x value).length := by
    change body.1.length ≤ 6 * ((unaffected body x value).length + 1) at many
    change 6 * (max k 6 + 1) < body.1.length at large
    omega
  exact pivot_phase_declines frame pieceReady detail hx connected twin (phases value)
    (lt_of_le_of_lt (le_max_left k 6) enough) (lt_of_le_of_lt (le_max_right k 6) enough)

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_selected_pivot_branch_declines (f : CNF Nat) {ns : Names}
    (part : ns ∈ regions (Components.scaffold (observedRaw f))) {p : SharedPivot.Pair}
    (selected : SharedPivot.pick (Components.piece (observedRaw f) ns) = some p) {k : Nat}
    (large : 6 * (max k 6 + 1) < (componentGraph visibleNames (attackGraph f) ns).1.length) (value : Bool) :
    SharedPivot.solveBranch k (if value then p.2 else p.1) = none := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  exact padded_component_pivot_branch_declines good (LocalRank.Tables.collect_spec hit).1
    (raw_collected_reports good hit) part selected large value

theorem observed_large_component_declines (f : CNF Nat) {k : Nat} (large : 6 * (max k 6 + 1) < f.numVars) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),
      SharedPivot.decide k (Components.piece (observedRaw f) ns) = none := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have reports := raw_collected_reports good hit
  obtain ⟨ns,part,size⟩ := observed_has_large_component f
  let piece := Components.piece (observedRaw f) ns
  let body := componentGraph visibleNames (attackGraph f) ns
  have shape := scaffold_colour_data good ready reports
  have frame := component_graph_frame good shape part
  have detail := component_reports good ready reports part
  have exteriorLive : (observedRaw f).1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [reports.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨_,_,_,rfl⟩ := outside_data hr
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]
  have pieceReady := Components.piece_ready ready exteriorLive (List.mem_cons_of_mem [] part)
  obtain ⟨s,assembled,_,_⟩ := component_assembly_rank good ready reports part
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ frame.nonempty
  have available : visibleNames (key v 0) ∈ SharedPivot.names piece := by
    apply List.mem_dedup.mpr
    apply List.mem_append_left
    rw [detail.frame,CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior frame hv 0))
  have canPick := (SharedPivot.pick_domain piece).mpr ⟨_,available,
    SharedPivot.assemble_phase_total pieceReady (by simp [assembled]) _⟩
  obtain ⟨p,picked⟩ := Option.isSome_iff_exists.mp canPick
  have largePart := large.trans_le size
  have left : SharedPivot.solveBranch k p.1 = none :=
    observed_selected_pivot_branch_declines f part picked largePart false
  have right : SharedPivot.solveBranch k p.2 = none :=
    observed_selected_pivot_branch_declines f part picked largePart true
  have init : SharedPivot.solveBranch k s = none := by
    apply unconditioned_component_branch_none good ready reports part assembled
    · omega
    · omega
  refine ⟨ns,part,?_⟩
  change SharedPivot.decide k piece = none
  have start : Entry.assemble piece = some s := assembled
  simp only [SharedPivot.decide,start,Option.bind_some,init,Option.orElse_none,picked,SharedPivot.fromPair,left,right]
  rfl

theorem observed_satisfiable_part_scan_declines (f : CNF Nat) {k : Nat}
    (large : 6 * (max k 6 + 1) < f.numVars) (sat : f.Satisfiable) : Components.solveParts k (observedRaw f) = none := by
  let batch := observedRaw f
  have ready := (LocalRank.Tables.collect_spec (observed_raw_hit f)).1
  obtain ⟨a,model⟩ := (observed_raw_exact f).mpr sat
  have exteriorLive : batch.1.Satisfiable := ⟨a,model.1⟩
  have gate : TwoSAT.solve batch.1 = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨ready.1,exteriorLive⟩
  let replies := (Components.blocks batch).map (fun ns => SharedPivot.decide k (Components.piece batch ns))
  have noFalse : replies.contains (some false) = false := by
    apply Bool.eq_false_iff.mpr
    intro rejected
    obtain ⟨ns,part,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
    have answer := (SharedPivot.decide_exact (Components.piece_ready ready exteriorLive part) no).mpr
      ⟨a,Components.model_local model ns⟩
    exact Bool.false_ne_true answer
  obtain ⟨ns,part,unknown⟩ := observed_large_component_declines f large
  have noneIn : none ∈ replies := List.mem_map.mpr ⟨ns,List.mem_cons_of_mem [] part,unknown⟩
  have notAll : replies.all (· == some true) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have impossible := List.all_eq_true.mp all none noneIn
    exact Bool.false_ne_true impossible
  change Components.solveWith k batch (Components.blocks batch) = none
  rw [Components.solveWith,ite_eq_left gate]
  change Components.Answers.mergeAnswers replies = none
  simp only [Components.Answers.mergeAnswers,noFalse,notAll,Bool.false_eq_true,ite_false]

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
