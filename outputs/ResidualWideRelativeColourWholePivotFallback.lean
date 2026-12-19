import ResidualWideRelativeColourWholePivotBlock

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable Proper adjacent)
open Entry.Exterior (Batch Ready stamp)
open SharedPivot (phase)
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions)

set_option maxHeartbeats 1500000

theorem painting_batch_model {code : Nat ↪ Nat} {g : Graph} {batch : Batch} (good : Frame g)
    (ready : Ready batch) (reports : ReportsAt code g batch) {paint : Nat → Color} (proper : Proper g paint) :
    ∃ a,Entry.Exterior.Model batch a ∧ ∀ v c,a (code (key v c)) = (c == paint v) := by
  obtain ⟨a,read,_⟩ := lift_bits code (fun v c => c == paint v) (fun _ => false)
  refine ⟨a,⟨?_,?_⟩,read⟩
  · rw [reports.frame]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,c,rfl⟩ := outside_data used
    obtain ⟨u,v⟩ := good.edges_scoped e he
    have apart := proper e.1 u e.2 v (ColourApexFold.adjacent_iff.mpr (Or.inl he))
    by_cases h : c = paint e.1
    · simp [forbid,mutexRow,Clause.relabel,Clause.eval_cons,Literal.eval,read,h,apart]
    · simp [forbid,mutexRow,Clause.relabel,Clause.eval_cons,Literal.eval,read,h]
  · intro r hr
    obtain ⟨v,_,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    have same : stamp r.1 a = stampAt code b v (paint v) := by
      rw [report_scope ready hr shape]
      simp only [stamp,stampAt,Clause.relabel,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro n hn
      obtain ⟨c,rfl⟩ := scope_mem.mp ((shape.1 _).mp hn)
      apply congrArg (code (key v c),·)
      rw [read v c]
      simp [one,key_eq]
    exact same.symm ▸ data_at_row shape (paint v)

theorem colouring_both_pivot_models {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (colourable : Colourable g 3)
    (x : Nat) (i : Color) (value : Bool) : ∃ a,Entry.Exterior.Model (phase batch (pivotKey code x i) value) a := by
  obtain ⟨paint,proper⟩ := colourable
  obtain ⟨c,read⟩ : ∃ c : Color,(i == c) = value := by
    cases value
    · by_cases h : i = 0
      · exact ⟨1,by rw [h]; decide⟩
      · exact ⟨0,by simp [h]⟩
    · exact ⟨i,by simp⟩
  let perm := Equiv.swap (paint x) c
  have same : Proper g (perm ∘ paint) :=
    fun u hu v hv adj eq => proper u hu v hv adj (perm.injective eq)
  obtain ⟨a,model,bits⟩ := painting_batch_model good ready reports same
  apply (SharedPivot.phase_exact ready (pivotKey code x i) value).mpr
  refine ⟨a,model,?_⟩
  rw [pivotKey,bits]
  simpa [Function.comp_def,perm] using read

theorem whole_unconditioned_branch_declines {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {old : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (part : old ∈ regions (Components.scaffold batch))
    {s : State} (hit : Entry.assemble batch = some s) (sat : Satisfiable s) {k : Nat}
    (large : max k 6 < (componentGraph code g old).1.length) : SharedPivot.solveBranch k s = none := by
  let body := componentGraph code g old
  have sub : body.1 ⊆ g.1 := fun _ h => (List.mem_filter.mp h).1
  have unique : body.1.Nodup := good.vertices_unique.filter _
  have same (a : Nat → Bool) : (parityBoard code (g.1,[])).Holds (splice (colourSites code g.1) (fun _ => false) a) ↔
      (parityBoard code (g.1,[])).Holds a := board_agrees (fun n hn => by simp [splice,hn])
  have source : ParitySlice code g.1 (fun _ => false) s.1 := fun a =>
    (assembled_board_exact ready reports hit _).trans (same a)
  have projected : ParitySlice code g.1 (fun _ => false) (Repair.expose s).1 := fun a =>
    (assembled_project_board_exact good ready reports hit _).trans (same a)
  obtain ⟨ns,used,contains⟩ := unconditioned_scope_covers_old good ready reports part hit
  have sites := old_component_contains_sites (scaffold_colour_data good ready reports) part
  exact solve_branch_declines_with_block sat sub unique good.vertices_unique source projected used
    (fun _ hn => contains (sites hn)) (unconditioned_pair_peel_bypass good ready reports hit k)
    (lt_of_le_of_lt (le_max_left _ _) large) (lt_of_le_of_lt (le_max_right _ _) large)

theorem whole_padded_phase_declines {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {old : Names}
    (good : Frame (padded g)) (ready : Ready batch) (reports : ReportsAt code (padded g) batch)
    (part : old ∈ regions (Components.scaffold batch)) {x : Nat} (hx : x ∈ (padded g).1) (i : Color) (value : Bool)
    {s : State} (hit : Entry.assemble (phase batch (pivotKey code x i) value) = some s) (sat : Satisfiable s) {k : Nat}
    (large : 6 * (max k 6 + 1) < (componentGraph code (padded g) old).1.length) : SharedPivot.solveBranch k s = none := by
  let body := componentGraph code (padded g) old
  let chosen := unaffected body x value
  let all := unaffected (padded g) x value
  have original := scaffold_colour_data good ready reports
  have sub : chosen ⊆ all := by
    intro v hv
    obtain ⟨live,apart,edge⟩ := mem_unaffected.mp hv
    rw [component_preserves_neighbours original part live] at edge
    exact mem_unaffected.mpr ⟨(List.mem_filter.mp live).1,apart,edge⟩
  have unique : chosen.Nodup := (good.vertices_unique.filter _).filter _
  have allUnique : all.Nodup := good.vertices_unique.filter _
  obtain ⟨twin⟩ := padded_pivot_twin hx
  obtain ⟨ns,used,exact_⟩ := phase_scope_of_old good ready reports hx twin hit part
  have covers : colourSites code chosen ⊆ ns := by
    intro n hn
    obtain ⟨v,hv,fromSite⟩ := List.mem_flatMap.mp hn
    obtain ⟨live,apart,_⟩ := mem_unaffected.mp hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp fromSite
    obtain ⟨c,rfl⟩ := scope_mem.mp hy
    have inside := old_component_contains_sites original part
      (List.mem_flatMap.mpr ⟨v,live,List.mem_map_of_mem (in_scope v c)⟩)
    exact (exact_ _).mpr ⟨inside,fun eq => apart (key_eq.mp (code.injective eq)).1⟩
  obtain ⟨_,source,_⟩ := assembled_pivot_slice good ready reports hx i value hit
  obtain ⟨_,projected⟩ := assembled_pivot_project_slice good ready reports hx i value hit
  have limit : body.1.length ≤ 6 * (chosen.length + 1) :=
    padded_component_unaffected_lower original part good.vertices_unique x value
  change 6 * (max k 6 + 1) < body.1.length at large
  have many : max k 6 < chosen.length := by omega
  have fixed := whole_phase_pair_peel_fixed good ready reports hx twin hit k
  exact solve_branch_declines_with_block sat sub unique allUnique source projected used covers
    (congrArg (MixedComponents.solveDirect k) fixed) (lt_of_le_of_lt (le_max_left _ _) many)
    (lt_of_le_of_lt (le_max_right _ _) many)

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_full_batch_declines (f : CNF Nat) {k : Nat} (large : 6 * (max k 6 + 1) < f.numVars)
    (sat : f.Satisfiable) : SharedPivot.decide k (observedRaw f) = none := by
  let batch := observedRaw f
  let graph := attackGraph f
  have compiled := observed_raw_hit f
  rw [compiled_attack_hit] at compiled
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec compiled).1
  have details := raw_collected_reports good compiled
  have painting := (attack_graph_exact f).mpr sat
  obtain ⟨old,part,count⟩ := observed_has_large_component f
  have largePart := large.trans_le count
  obtain ⟨s,assembled⟩ := colour_assemble_total good ready details
  have satInitial : Satisfiable s := by
    obtain ⟨a,model⟩ := (observed_raw_exact f).mpr sat
    exact ⟨a,(Entry.assemble_exact ready assembled a).mpr model⟩
  have init : SharedPivot.solveBranch k s = none := by
    apply whole_unconditioned_branch_declines good ready details part assembled satInitial
    omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ good.nonempty
  have named : visibleNames (key v 0) ∈ SharedPivot.names batch := by
    apply List.mem_dedup.mpr
    apply List.mem_append_left
    rw [details.frame,CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior good hv 0))
  have canPick := (SharedPivot.pick_domain batch).mpr ⟨_,named,
    SharedPivot.assemble_phase_total ready (by simp [assembled]) _⟩
  obtain ⟨p,picked⟩ := Option.isSome_iff_exists.mp canPick
  obtain ⟨n,used,selected⟩ := List.exists_of_findSome?_eq_some picked
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices good ready details used
  have declines (value : Bool) {branch : State}
      (wrote : Entry.assemble (phase batch (pivotKey visibleNames x i) value) = some branch) :
      SharedPivot.solveBranch k branch = none := by
    obtain ⟨a,model⟩ := colouring_both_pivot_models good ready details painting x i value
    have satBranch : Satisfiable branch := ⟨a,(Entry.assemble_exact (SharedPivot.phase_ready ready _ _) wrote a).mpr model⟩
    exact whole_padded_phase_declines good ready details part hx i value wrote satBranch largePart
  obtain ⟨left,right⟩ := SharedPivot.forPivot_data selected
  have a := declines false left
  have b := declines true right
  change SharedPivot.decide k batch = none
  have start : Entry.assemble batch = some s := assembled
  simp only [SharedPivot.decide,start,Option.bind_some,init,Option.orElse_none,picked,SharedPivot.fromPair,a,b]
  rfl

theorem observed_context_elimination_declines (f : CNF Nat) {k : Nat} (large : 6 * (max k 6 + 1) < f.numVars)
    (sat : f.Satisfiable) : ContextElimination.decide k (observedRaw f) = none := by
  rw [observed_raw_skip_to_components]
  exact (by
    simp only [Components.decide,observed_satisfiable_part_scan_declines f large sat,Option.orElse_none,
      observed_full_batch_declines f large sat])

theorem compiled_context_attempt_declines (f : CNF Nat) (large : 42 < f.numVars) (sat : f.Satisfiable) :
    ContextElimination.attempt 4 8 (compiledAttack f) = none := by
  unfold ContextElimination.attempt
  rw [observed_raw_hit f,Option.bind_some]
  exact observed_context_elimination_declines f (k := 4) large sat

def positiveTripleFamily (n : Nat) : CNF Nat :=
  (List.range n).map fun v => [(v+2,true),(0,true),(1,true)]

theorem positive_triple_family_declines (k m : Nat) :
    let f := positiveTripleFamily (6 * (max k 6 + 1) + 1 + m)
    (∀ r ∈ f,r.length = 3) ∧ f.Satisfiable ∧ m ≤ f.numVars ∧ ContextElimination.decide k (observedRaw f) = none := by
  let n := 6 * (max k 6 + 1) + 1 + m
  let f := positiveTripleFamily n
  have good : f.Satisfiable := by
    refine ⟨fun _ => true,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    rfl
  have each : (List.range n).map (· + 2) ⊆ f.distinctVars := by
    intro v used
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
    have row : [(w + 2,true),(0,true),(1,true)] ∈ f := List.mem_map_of_mem hw
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,row,true,List.mem_cons_self⟩)
  have unique : ((List.range n).map (· + 2)).Nodup :=
    List.nodup_range.map (fun _ _ eq => Nat.add_right_cancel eq)
  have enough : n ≤ f.numVars := by
    simpa only [List.length_map,List.length_range,CNF.length_distinctVars] using unique.length_le_of_subset each
  change (∀ r ∈ f,r.length = 3) ∧ f.Satisfiable ∧ m ≤ f.numVars ∧ ContextElimination.decide k (observedRaw f) = none
  refine ⟨?_,good,by omega,observed_context_elimination_declines f (by omega) good⟩
  intro r used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  rfl

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
