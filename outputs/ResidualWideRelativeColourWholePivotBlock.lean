import ResidualWideRelativeColourWholePivotPartition
import ResidualWideRelativeColourPivotDecision

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open Entry.Exterior (Batch Ready)
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed)

namespace MixedComponents
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (affine_closed satisfies_local solve_block_exact)
end MixedComponents

namespace Repair
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose_sat)
end Repair

set_option maxHeartbeats 1450000

theorem smaller_slice {code : Nat ↪ Nat} {all chosen : Names} {base : Nat → Bool} {s : State} {area : Names}
    (sub : chosen ⊆ all) (covers : colourSites code chosen ⊆ area) (slice : ParitySlice code all base s.1) :
    ∃ base',ParitySlice code chosen base' (MixedComponents.localState s area).1 := by
  obtain ⟨ok,_,valid,_,_⟩ := parity_flip_witness code all 0
  let start := splice (colourSites code all) base ok
  have keep : colourSites code chosen ⊆ colourSites code all := by
    intro n hn
    obtain ⟨v,hv,local_⟩ := List.mem_flatMap.mp hn
    exact List.mem_flatMap.mpr ⟨v,sub hv,local_⟩
  have starts : s.1.Holds start := (slice ok).mpr valid
  refine ⟨start,fun a => ?_⟩
  let extend := splice (colourSites code chosen) ok a
  have equality : splice (colourSites code all) base extend = splice (colourSites code chosen) start a := by
    funext n
    by_cases h : n ∈ colourSites code chosen
    · have h' := keep h
      simp [splice,extend,h,h']
    · simp [splice,extend,start,h]
  have board : (parityBoard code (all,[])).Holds extend ↔ (parityBoard code (chosen,[])).Holds a := by
    constructor
    · intro every e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      apply (equation_agrees (a := extend) ?_).mp (every _ (List.mem_map_of_mem (sub hv)))
      intro n hn
      have inside : n ∈ colourSites code chosen := List.mem_flatMap.mpr ⟨v,hv,hn⟩
      simp [extend,splice,inside]
    · intro every e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      by_cases inside : v ∈ chosen
      · apply (equation_agrees (a := extend) ?_).mpr (every _ (List.mem_map_of_mem inside))
        intro n hn
        have use : n ∈ colourSites code chosen := List.mem_flatMap.mpr ⟨v,inside,hn⟩
        simp [extend,splice,use]
      · apply (equation_agrees (a := extend) ?_).mpr (valid _ (List.mem_map_of_mem hv))
        intro n hn
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
        obtain ⟨c,rfl⟩ := scope_mem.mp hy
        have off : code (key v c) ∉ colourSites code chosen := fun h => inside ((colour_sites_key ..).mp h)
        simp [extend,splice,off]
  have major : s.1.Holds (splice (colourSites code chosen) start a) ↔ (parityBoard code (chosen,[])).Holds a := by
    rw [← equality]
    exact (slice extend).trans board
  refine Iff.trans ?_ major
  constructor
  · intro local_ e he
    by_cases intersects : e.vars.any area.contains = true
    · exact local_ e (List.mem_filter.mpr ⟨he,intersects⟩)
    · apply (equation_agrees (a := start) ?_).mp (starts e he)
      intro n hn
      have off : n ∉ colourSites code chosen := fun live => intersects
        (List.any_eq_true.mpr ⟨n,hn,List.contains_iff_mem.mpr (covers live)⟩)
      simp [splice,off]
  · intro whole e he
    exact whole e (List.mem_filter.mp he).1

private theorem exposed_retains_labels (s : State) : XORSAT.labels (Repair.expose s).1 ⊆ (Repair.expose s).2.vars := by
  intro n hn
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hn
  have original := (AffineRows.project_board s.1 (AffineAbsorption.hidden (s,[])) e he).subset used
  by_contra absent
  change n ∉ s.2.vars at absent
  have hidden : n ∈ AffineAbsorption.hidden (s,[]) := List.mem_filter.mpr ⟨original,by simpa using absent⟩
  exact AffineRows.project_omits s.1 _ hidden e he used

private theorem local_retains_labels {s : State} {area : Names} (part : area ∈ MixedComponents.scopes s)
    (kept : XORSAT.labels s.1 ⊆ s.2.vars) :
    XORSAT.labels (MixedComponents.localState s area).1 ⊆ (MixedComponents.localState s area).2.vars := by
  intro n hn
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hn
  have seen := MixedComponents.affine_closed part he used
  have original := XORSAT.mem_labels.mpr ⟨e,(List.mem_filter.mp he).1,used⟩
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (kept original)
  exact CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨hr,(n,b),hl,seen⟩,b,hl⟩

theorem exposed_slice_block_declines {code : Nat ↪ Nat} {all chosen : Names} {base : Nat → Bool} {s : State} {area : Names}
    (sub : chosen ⊆ all) (covers : colourSites code chosen ⊆ area)
    (slice : ParitySlice code all base (Repair.expose s).1) (part : area ∈ MixedComponents.scopes (Repair.expose s))
    (unique : chosen.Nodup) {k : Nat} (rank : k < chosen.length) (tiny : 6 < chosen.length) :
    MixedComponents.solveBlock k (MixedComponents.localState (Repair.expose s) area) = none := by
  let out := Repair.expose s
  let block := MixedComponents.localState out area
  obtain ⟨localBase,projected⟩ := smaller_slice sub covers slice
  have keep := local_retains_labels part (exposed_retains_labels s)
  have projection : ParitySlice code chosen localBase (AffineRelativeBasis.project block).1 :=
    fun a => (project_preserves_visible block keep _).trans (projected a)
  have init := slice_packets_none unique projected rank tiny
  have compressed := slice_packets_none unique (separate_preserves_slice projection) rank tiny
  rw [MixedComponents.solveBlock,init,Option.orElse_none]
  exact compressed

private theorem exposed_direct_declines {s : State} {area : Names} (sat : Satisfiable s) {k : Nat}
    (part : area ∈ MixedComponents.scopes (Repair.expose s))
    (declined : MixedComponents.solveBlock k (MixedComponents.localState (Repair.expose s) area) = none) :
    MixedComponents.solveDirect k (Repair.expose s) = none := by
  let out := Repair.expose s
  have model := (Repair.expose_sat s).mpr sat
  let replies := (MixedComponents.scopes out).map (fun ns => MixedComponents.solveBlock k (MixedComponents.localState out ns))
  have noFalse : replies.contains (some false) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨ns,_,ans⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact Bool.false_ne_true ((MixedComponents.solve_block_exact ans).mpr (MixedComponents.satisfies_local model ns))
  have hasNone : none ∈ replies := List.mem_map.mpr ⟨area,part,declined⟩
  have notAll : replies.all (· == some true) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.false_ne_true (List.all_eq_true.mp h none hasNone)
  have consistent : MixedComponents.inconsistent out = false := by
    obtain ⟨a,affine,ordinary⟩ := model
    apply Bool.eq_false_iff.mpr
    intro h
    have reason : out.2.contains [] = true ∨ out.1.any MixedComponents.impossibleRow = true := by
      simpa only [MixedComponents.inconsistent,Bool.or_eq_true] using h
    rcases reason with row | eq
    · have empty := (CNF.eval_eq_true_iff ..).mp ordinary [] (List.contains_iff_mem.mp row)
      exact Bool.false_ne_true empty
    · obtain ⟨e,he,found⟩ := List.any_eq_true.mp eq
      obtain ⟨empty,yes⟩ := Bool.and_eq_true_iff.mp found
      have check := affine e he
      simp [AffineEquation.Holds,List.isEmpty_iff.mp empty,yes,Bool.zero_eq_false] at check
  change MixedComponents.run (MixedComponents.solveBlock k) out = none
  rw [MixedComponents.run,ite_eq_right (by simp [consistent])]
  change MixedComponents.mergeAnswers replies = none
  simp only [MixedComponents.mergeAnswers,noFalse,notAll,Bool.false_eq_true,ite_false]

theorem solve_branch_declines_with_block {code : Nat ↪ Nat} {all chosen : Names} {base base' : Nat → Bool} {s : State}
    (sat : Satisfiable s) (sub : chosen ⊆ all) (unique : chosen.Nodup) (allUnique : all.Nodup)
    (original : ParitySlice code all base s.1) (exposed : ParitySlice code all base' (Repair.expose s).1)
    {area : Names} (part : area ∈ MixedComponents.scopes (Repair.expose s)) (covers : colourSites code chosen ⊆ area)
    {k : Nat} (bypass : Entry.MixedSolver.attempt k s = MixedComponents.solveDirect k (Repair.expose s))
    (rank : k < chosen.length) (tiny : 6 < chosen.length) : SharedPivot.solveBranch k s = none := by
  have allLarge := tiny.trans_le (unique.length_le_of_subset sub)
  have compare : all.length ≤ (SharedPivot.summaryNames s).length := by
    apply (parity_slice_labels_lower allUnique original).trans
    apply (XORSAT.nodup_labels s.1).length_le_of_subset
    exact fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h)
  have noTiny : SharedPivot.solveTiny s = none := by
    simp [SharedPivot.solveTiny,Nat.not_le_of_lt (allLarge.trans_le compare)]
  have notEmpty : all ≠ [] := by intro h; simp [h] at allLarge
  obtain ⟨e,he,wide⟩ := parity_slice_has_wide notEmpty original
  have noNarrow : SharedPivot.solveNarrow s = none := by
    have no : s.1.all SharedPivot.Narrow.narrowRow = false := by
      apply Bool.eq_false_iff.mpr
      intro every
      exact Nat.not_le_of_lt wide (of_decide_eq_true (List.all_eq_true.mp every e he))
    simp [SharedPivot.solveNarrow,no]
  have block := exposed_slice_block_declines sub covers exposed part unique rank tiny
  rw [SharedPivot.solveBranch,noTiny,noNarrow,Option.orElse_none,Option.orElse_none,bypass]
  exact exposed_direct_declines sat part block

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
