import ResidualWideRelativeColourPairPeelBarrier

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph)
open Entry.Exterior (Batch Ready)
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions region_cover)

namespace Packets
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (solveSmall solvePreparedPackets solveCompressed)
end Packets

namespace MixedComponents
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (run inconsistent impossibleRow mergeAnswers solve_direct_poly)
end MixedComponents

set_option maxHeartbeats 1050000

private theorem assembled_no_empty {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (reports : ReportsAt code g batch) (hit : Entry.assemble batch = some s) : [] ∉ s.2 := by
  intro h
  obtain ⟨_,rfl⟩ := assemble_parts hit
  rcases List.mem_append.mp h with exterior_ | local_
  · rw [reports.frame] at exterior_
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp exterior_
    obtain ⟨e,_,d,rfl⟩ := outside_data hr
    contradiction
  · obtain ⟨piece,seen,empty⟩ := List.mem_flatMap.mp local_
    obtain ⟨r,hr,wrote⟩ := List.mem_filterMap.mp seen
    obtain ⟨v,_,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    have yes := (WideRelativeCompletion.compile_fits wrote).2.2.1 _
      (List.mem_map_of_mem (f := Entry.word) (data_at_row shape 0))
    have model := (WideRelativeCompletion.check_exact ..).mp yes
    have bad := (CNF.eval_eq_true_iff ..).mp model.2 [] empty
    simp at bad

private theorem exposed_no_empty_affine {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) {e : AffineEquation Nat} (he : e ∈ (Repair.expose s).1) : e.vars ≠ [] := by
  intro empty
  obtain ⟨w,live,_⟩ := parity_board_extends_two code g (held := []) (by decide) (fun _ => false)
  have holds := (assembled_project_board_exact good ready reports hit w).mpr live e he
  change e ∈ AffineRows.project s.1 (AffineAbsorption.hidden (s,[])) at he
  rw [assembled_project_uses_no_hidden good ready reports hit] at he
  change e ∈ AffineRows.normalize (XORSAT.labels s.1) s.1 at he
  have nontrivial := (List.mem_filter.mp (List.mem_dedup.mp he)).2
  simp only [AffineRows.nontrivial,empty,List.isEmpty_nil,Bool.not_true,Bool.false_or] at nontrivial
  simp [AffineEquation.Holds,empty,nontrivial,Bool.zero_eq_false] at holds

private theorem mixed_whole {s : State} {area : Names} (single : MixedComponents.scopes s = [area])
    (notEmpty : [] ∉ s.2) (noConstant : ∀ e ∈ s.1,e.vars ≠ []) :
    MixedComponents.localState s area = s := by
  have all (n : Nat) (hn : n ∈ (MixedComponents.scaffold s).vars) : n ∈ area := by
    obtain ⟨b,hb,seen⟩ := region_cover hn
    change b ∈ MixedComponents.scopes s at hb
    rw [single] at hb
    exact List.mem_singleton.mp hb ▸ seen
  apply Prod.ext
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (noConstant e he)
    have present : v ∈ (MixedComponents.scaffold s).vars := CNF.mem_vars.mpr
      ⟨MixedComponents.rowSupport e,List.mem_append_right _ (List.mem_map_of_mem he),true,List.mem_map_of_mem hv⟩
    exact List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr (all v present)⟩
  · apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (fun nil => notEmpty (nil ▸ hr))
    have present : l.1 ∈ (MixedComponents.scaffold s).vars :=
      CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,l.2,hl⟩
    exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (all l.1 present)⟩

private theorem projection_on_retained {s : State} (keep : XORSAT.labels s.1 ⊆ s.2.vars) (a : Nat → Bool) :
    (AffineRelativeBasis.project s).1.Holds a ↔ s.1.Holds a := by
  have noHidden : AffineAbsorption.hidden (s,[]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro n hn
    simpa using keep hn
  change (AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))).Holds a ↔ _
  rw [noHidden,AffineRows.project_exact]
  exact ⟨fun ⟨w,agrees,fit⟩ => (funext fun n => agrees n List.not_mem_nil) ▸ fit,
    fun fit => ⟨a,fun _ _ => rfl,fit⟩⟩

private theorem exposed_labels_in_binary {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : XORSAT.labels (Repair.expose s).1 ⊆ (Repair.expose s).2.vars := by
  intro n hn
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hn
  obtain ⟨v,hv,scopeE⟩ := exposed_affine_scoped good ready reports hit he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (scopeE used)
  obtain ⟨c,rfl⟩ := scope_mem.mp hx
  have ext : code (key v c) ∈ batch.1.vars := by
    rw [reports.frame,CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior good hv c))
  obtain ⟨r,hr,a,hl⟩ := CNF.mem_vars.mp ext
  exact CNF.mem_vars.mpr ⟨r,assembled_exterior_subset hit hr,a,hl⟩

theorem large_parity_budget_none {code : Nat ↪ Nat} {g : Graph} {s : State} {k : Nat}
    (unique : g.1.Nodup) (same : ∀ a,s.1.Holds a ↔ (parityBoard code g).Holds a)
    (small : k < g.1.length) (tiny : 6 < g.1.length) : Packets.solvePreparedPackets k s = none := by
  have vCount : 6 < (XORSAT.labels s.1).length := tiny.trans_le (parity_board_labels_lower unique same)
  have aCount : k < s.1.length := small.trans_le (parity_board_rank_lower unique same)
  have budget : AffineRelativeBasis.solveBudget k s = none := by
    cases h : AffineRelativeBasis.solveBudget k s with
    | none => rfl
    | some _ => exact (Nat.not_le_of_lt aCount ((AffineRelativeBasis.solveBudget_domain k s).mp (by simp [h])).1).elim
  unfold Packets.solvePreparedPackets Packets.solveSmall
  simp [budget,Nat.not_le_of_lt vCount]

private theorem observed_piece_context {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) : Frame (componentGraph code g ns) ∧
      Ready (Components.piece batch ns) ∧ ReportsAt code (componentGraph code g ns) (Components.piece batch ns) := by
  have extLive : batch.1.Satisfiable := by
    refine ⟨fun _ => false,?_⟩
    rw [reports.frame,CNF.eval_relabel]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,_,c,rfl⟩ := outside_data hr
    simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,Clause.eval_cons,Literal.eval]
  exact ⟨component_graph_frame good (scaffold_colour_data good ready reports) part,
    Components.piece_ready ready extLive (List.mem_cons_of_mem [] part),component_reports good ready reports part⟩

theorem unconditioned_component_mixed_none {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) {s : State} (hit : Entry.assemble (Components.piece batch ns) = some s)
    {k : Nat} (small : k < (componentGraph code g ns).1.length) (tiny : 6 < (componentGraph code g ns).1.length) :
    Entry.MixedSolver.attempt k s = none := by
  let g' := componentGraph code g ns
  obtain ⟨frame,read,detail⟩ := observed_piece_context good ready reports part
  have hBoard (a : Nat → Bool) : (Repair.expose s).1.Holds a ↔ (parityBoard code g').Holds a :=
    assembled_project_board_exact frame read detail hit a
  have hProject (a : Nat → Bool) : (AffineRelativeBasis.project (Repair.expose s)).1.Holds a ↔
      (parityBoard code g').Holds a := (projection_on_retained (exposed_labels_in_binary frame read detail hit) a).trans (hBoard a)
  have hCompress := separate_preserves_colour_board hProject
  have first := large_parity_budget_none frame.vertices_unique hBoard small tiny
  have second := large_parity_budget_none frame.vertices_unique hCompress small tiny
  have nonEmpty : [] ∉ (Repair.expose s).2 := assembled_no_empty (s := s) detail hit
  have noConstant (e : AffineEquation Nat) (he : e ∈ (Repair.expose s).1) : e.vars ≠ [] :=
    exposed_no_empty_affine frame read detail hit he
  obtain ⟨area,one,_⟩ := exposed_component_has_one_scope good ready reports part hit
  have eq := mixed_whole one nonEmpty noConstant
  have consistent : MixedComponents.inconsistent (Repair.expose s) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have why : (Repair.expose s).2.contains [] = true ∨ (Repair.expose s).1.any MixedComponents.impossibleRow = true := by
      simpa only [MixedComponents.inconsistent,Bool.or_eq_true] using bad
    rcases why with empty | impossible
    · exact nonEmpty (List.contains_iff_mem.mp empty)
    · obtain ⟨e,he,constant⟩ := List.any_eq_true.mp impossible
      exact noConstant e he (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp constant).1)
  rw [unconditioned_pair_peel_bypass frame read detail hit]
  unfold MixedComponents.solveDirect MixedComponents.run
  simp only [consistent,Bool.false_eq_true,ite_false,one,List.map_cons,List.map_nil,eq,MixedComponents.solveBlock,
    first,Option.orElse_none,Packets.solveCompressed,second]
  rfl

theorem large_parity_tiny_none {code : Nat ↪ Nat} {g : Graph} {s : State}
    (unique : g.1.Nodup) (same : ∀ a,s.1.Holds a ↔ (parityBoard code g).Holds a)
    (tiny : 6 < g.1.length) : SharedPivot.solveTiny s = none := by
  have all : XORSAT.labels s.1 ⊆ SharedPivot.summaryNames s := fun _ h =>
    List.mem_dedup.mpr (List.mem_append_right _ h)
  have ge := (XORSAT.nodup_labels s.1).length_le_of_subset all
  have refuse := Nat.not_le_of_lt (tiny.trans_le ((parity_board_labels_lower unique same).trans ge))
  simp [SharedPivot.solveTiny,refuse]

theorem nonempty_parity_narrow_none {code : Nat ↪ Nat} {g : Graph} {s : State}
    (present : g.1 ≠ []) (same : ∀ a,s.1.Holds a ↔ (parityBoard code g).Holds a) : SharedPivot.solveNarrow s = none := by
  have refuse : s.1.all SharedPivot.Narrow.narrowRow = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have zero : s.1.Holds (fun _ => false) := by
      intro e he
      have short := of_decide_eq_true (List.all_eq_true.mp all e he)
      exact parity_has_no_narrow_constraint (code := code) (g := g) short (fun a ha => (same a).mpr ha e he) _
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ present
    have impossible := (same _).mp zero _ (List.mem_map_of_mem (f := taggedEquation code) hv)
    change ([false,false,false] : List Bool).sum = true at impossible
    contradiction
  simp [SharedPivot.solveNarrow,refuse]

theorem unconditioned_component_branch_none {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (part : ns ∈ regions (Components.scaffold batch)) {s : State} (hit : Entry.assemble (Components.piece batch ns) = some s)
    {k : Nat} (small : k < (componentGraph code g ns).1.length) (tiny : 6 < (componentGraph code g ns).1.length) :
    SharedPivot.solveBranch k s = none := by
  obtain ⟨frame,read,detail⟩ := observed_piece_context good ready reports part
  have same := assembled_board_exact read detail hit
  rw [SharedPivot.solveBranch,large_parity_tiny_none frame.vertices_unique same tiny,
    nonempty_parity_narrow_none frame.nonempty same,Option.orElse_none,Option.orElse_none]
  exact unconditioned_component_mixed_none good ready reports part hit small tiny

theorem assembled_mixed_bypass {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (k : Nat) :
    (Entry.assemble batch).bind (Entry.MixedSolver.attempt k) =
      (Entry.assemble batch).bind (fun s => MixedComponents.solveDirect k (Repair.expose s)) := by
  cases h : Entry.assemble batch with
  | none => simp only [Option.bind_none]
  | some s =>
    simp only [Option.bind_some]
    exact unconditioned_pair_peel_bypass good ready reports h k

private abbrev C := encCNF
private abbrev R := encPair (encList encNat) (encPair C C)
private abbrev T := encPair C (encList R)
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption encBool

attribute [local irreducible] ComputableInPolyTime encPair encList Entry.assemble MixedComponents.solveDirect Repair.expose in
theorem assembled_mixed_bypass_poly (k : Nat) :
    ComputableInPolyTime (fun batch => (Entry.assemble batch).bind (fun s =>
      MixedComponents.solveDirect k (Repair.expose s))) T O := by
  have expose : ComputableInPolyTime Repair.expose M M :=
    CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.expose_poly
  have decide : ComputableInPolyTime (fun s => MixedComponents.solveDirect k (Repair.expose s)) M O :=
    (MixedComponents.solve_direct_poly k).comp expose
  have assemble : ComputableInPolyTime Entry.assemble T (encOption M) := Entry.assemble_poly
  refine (optionElimWithInput (body := fun (_ : Batch) s => MixedComponents.solveDirect k (Repair.expose s))
    assemble (const (encOut := O) none) (decide.comp (snd T M))).of_enc_eq ?_
  intro batch
  cases Entry.assemble batch <;> rfl

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_large_component_uses_pivot (f : CNF Nat) {k : Nat} (large : max k 6 < f.numVars) :
    ∃ ns ∈ regions (Components.scaffold (observedRaw f)),
      let piece := Components.piece (observedRaw f) ns
      SharedPivot.decide k piece = (SharedPivot.pick piece).bind (SharedPivot.fromPair k) := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have detail := raw_collected_reports good hit
  obtain ⟨ns,part,largePart⟩ := observed_has_large_component f
  obtain ⟨s,found,_,_⟩ := component_assembly_rank good ready detail part
  have smaller := (lt_of_le_of_lt (le_max_left k 6) large).trans_le largePart
  have beyondTiny := (lt_of_le_of_lt (le_max_right k 6) large).trans_le largePart
  have before := unconditioned_component_branch_none good ready detail part found smaller beyondTiny
  exact ⟨ns,part,by simp only [SharedPivot.decide,found,Option.bind_some,before,Option.orElse_none]⟩

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
