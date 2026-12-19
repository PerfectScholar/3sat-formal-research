import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegion
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeelExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion.Examples

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL Cslib.Complexity
open RegionPeel.Examples (openState blockedState reordered label)

set_option maxHeartbeats 480000
attribute [local irreducible] Ports.flood Ports.parts MixedRegion.geometry MixedRegion.replace MixedRegion.pick

private theorem openWidth : Width openState := by
  change ∀ c ∈ ([[(10,true)],[(12,false)]] : CNF Nat),c.length ≤ 2
  decide
private theorem blockedWidth : Width blockedState := by
  change ∀ c ∈ ([[(10,true)],[(12,false)],[(14,true)]] : CNF Nat),c.length ≤ 2
  decide

private def boundary : Ports.Ends := (10,12)

private def internal : List Nat := RegionPeel.cycleInterior label

private def scope (s : State) : List Nat :=
  Ports.flood (Ports.interiorGraph (geometry s) boundary)
    (Ports.interiorNames (geometry s) boundary) 14

private theorem between {s : State} {r : Triple} {x y : Nat} (row : r ∈ s.2)
    (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r)
    (xFirst : x ≠ 10) (xSecond : x ≠ 12) (yFirst : y ≠ 10) (ySecond : y ≠ 12)
    (apart : x ≠ y) : Merge.Arc (Ports.interiorGraph (geometry s) boundary) x y := by
  have inGeom : r ∈ geometry s := by
    unfold geometry
    exact List.mem_append_left _ row
  exact (Ports.primal_link inGeom hx hy apart).imp
    (fun arc => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨arc,xFirst,yFirst⟩,xSecond,ySecond⟩)
    (fun arc => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨arc,yFirst,xFirst⟩,ySecond,xSecond⟩)

private theorem keep_vertices (board : CNF Nat) :
    ∀ v ∈ internal, v ∈ scope (board,reordered) := by
  intro v chosen
  change v ∈ [14,16,18,20,22] at chosen
  have arc₁ : Merge.Arc (Ports.interiorGraph (geometry (board,reordered)) boundary) 14 16 :=
    between (s := (board,reordered)) (r := (14,12,16)) (show (14,12,16) ∈ reordered by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have arc₂ : Merge.Arc (Ports.interiorGraph (geometry (board,reordered)) boundary) 16 18 :=
    between (s := (board,reordered)) (r := (16,14,18)) (show (16,14,18) ∈ reordered by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have arc₃ : Merge.Arc (Ports.interiorGraph (geometry (board,reordered)) boundary) 18 20 :=
    between (s := (board,reordered)) (r := (18,16,20)) (show (18,16,20) ∈ reordered by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have arc₄ : Merge.Arc (Ports.interiorGraph (geometry (board,reordered)) boundary) 20 22 :=
    between (s := (board,reordered)) (r := (20,18,22)) (show (20,18,22) ∈ reordered by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have allNames : v ∈ Pivot.names reordered := by
    exact (show ∀ x ∈ ([14,16,18,20,22] : List Nat),x ∈ Pivot.names reordered from by decide) v chosen
  have offer : v ∈ Ports.interiorNames (geometry (board,reordered)) boundary := by
    obtain ⟨r,used,lit⟩ := List.mem_flatMap.mp allNames
    have inGeom : r ∈ geometry (board,reordered) := by
      unfold geometry
      exact List.mem_append_left _ used
    refine Ports.mem_interiorNames.mpr ⟨List.mem_flatMap.mpr ⟨r,inGeom,lit⟩,?_,?_⟩
    · simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at *
      omega
    · simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at *
      omega
  refine Ports.flood_exact.mpr ⟨offer,?_⟩
  have start : Merge.Walk (Ports.interiorGraph (geometry (board,reordered)) boundary) 14 14 := .refl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
  rcases chosen with rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact start.tail arc₁
  · exact (start.tail arc₁).tail arc₂
  · exact ((start.tail arc₁).tail arc₂).tail arc₃
  · exact (((start.tail arc₁).tail arc₂).tail arc₃).tail arc₄

private theorem selected_part (board : CNF Nat) :
    scope (board,reordered) ∈ Ports.parts (geometry (board,reordered)) boundary := by
  have belong := keep_vertices board 14 (by decide)
  exact Ports.parts_exact.mpr ⟨14,(Ports.flood_exact.mp belong).1,rfl⟩

private theorem local_raw_is_all (board : CNF Nat) :
    Ports.body reordered (scope (board,reordered)) = reordered := by
  apply List.filter_eq_self.mpr
  intro r used
  have tested : ∀ t ∈ reordered,∃ v ∈ Pivot.rowNames t,v ∈ internal := by decide
  obtain ⟨x,hx,privateX⟩ := tested r used
  exact (Ports.touches_exact ..).mpr ⟨x,hx,keep_vertices board x privateX⟩

private theorem local_small (board : CNF Nat) :
    (packet (board,reordered) boundary (scope (board,reordered))).2.2.length ≤ 5 := by
  let keys := rawKeys reordered (scope (board,reordered))
  have sub : keys ⊆ internal := by
    intro x used
    change x ∈ (Pivot.names reordered).dedup.filter (scope (board,reordered)).contains at used
    obtain ⟨all,yes⟩ := List.mem_filter.mp used
    have inside := List.contains_iff_mem.mp yes
    have off := Ports.parts_interior (selected_part board) inside
    have finite : ∀ v ∈ Pivot.names reordered,v ∈ ([10,12] : List Nat) ∨ v ∈ internal := by decide
    rcases finite x (List.mem_dedup.mp all) with endpoint | interior
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at endpoint
      exact (endpoint.elim off.2.1 off.2.2).elim
    · exact interior
  have nodup : keys.Nodup := (List.filter_sublist (l := (Pivot.names reordered).dedup)
    (p := (scope (board,reordered)).contains)).nodup
    (List.nodup_dedup _)
  have small : keys.length ≤ internal.length := nodup.length_le_of_subset sub
  change (rawKeys (Ports.body reordered (scope (board,reordered))) _).length ≤ 5
  rw [local_raw_is_all board]
  exact small

theorem sample_cut_recognized (board : CNF Nat) :
    (MixedRegion.pick 5 (board,reordered)).isSome = true := by
  have part := selected_part board
  have test : qualifies 5 (board,reordered) boundary (scope (board,reordered)) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true (local_small board)⟩
    change !(Ports.body reordered (scope (board,reordered))).isEmpty = true
    rw [local_raw_is_all board]
    decide
  have portsOffered : boundary ∈ RegionPeel.portPairs (Projected.keys (board,reordered)) := by
    apply RegionPeel.portPairs_exact.mpr
    refine ⟨?_,?_⟩
    · exact List.mem_dedup.mpr (List.mem_append_right _
        (show (10 : Nat) ∈ Pivot.names reordered by decide))
    · exact List.mem_dedup.mpr (List.mem_append_right _
        (show (12 : Nat) ∈ Pivot.names reordered by decide))
  cases found : MixedRegion.pick 5 (board,reordered) with
  | some hit => rfl
  | none =>
    unfold MixedRegion.pick at found
    have bad := List.findSome?_eq_none_iff.mp found boundary portsOffered
    unfold pairPick at bad
    cases first : (Ports.parts (geometry (board,reordered)) boundary).find?
      (qualifies 5 (board,reordered) boundary)
    · exact (List.find?_eq_none.mp first _ part test).elim
    · simp [first] at bad

private def condensed (s : State) : State :=
  MixedRegion.replace 5 s boundary (scope s)

theorem condensed_raw_empty (board : CNF Nat) : (condensed (board,reordered)).2 = [] := by
  unfold condensed MixedRegion.replace
  change Ports.exterior reordered (scope (board,reordered)) = []
  apply List.filter_eq_nil_iff.mpr
  intro r present
  have live : r ∈ Ports.body reordered (scope (board,reordered)) := by
    rw [local_raw_is_all board]
    exact present
  have yes := (List.mem_filter.mp live).2
  change ¬(!Ports.touches (scope (board,reordered)) r = true)
  simp [yes]

theorem open_raw_empty : (condensed openState).2 = [] := condensed_raw_empty openState.1

theorem blocked_raw_empty : (condensed blockedState).2 = [] := condensed_raw_empty blockedState.1

private theorem binary_value {s : State} (width : Width s) (empty : s.2 = []) :
    TwoSAT.solve s.1 = true ↔ Sat s := by
  have width' : ∀ c ∈ s.1,c.length ≤ 2 := width
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width']
  simp [CNF.Satisfiable,Sat,Model,Source,empty]

theorem open_solved : TwoSAT.solve (condensed openState).1 = true := by
  have width : Width (condensed openState) :=
    MixedRegion.replace_width (limit := 5) (p := boundary) (inside := scope openState) openWidth
  have exactness : Sat (condensed openState) ↔ Sat openState :=
    MixedRegion.replace_sat (limit := 5) openWidth (selected_part openState.1) (local_small openState.1)
  apply (binary_value (s := condensed openState) width open_raw_empty).mpr
  apply exactness.mpr
  apply (RegionPeel.core_sat 5 openState).mp
  refine ⟨fun v => v == label 0,?_,?_⟩
  · rw [RegionPeel.core_frame]
    rfl
  · rw [RegionPeel.Examples.relabeled_empties]
    simp [Source]

theorem blocked_solved : TwoSAT.solve (condensed blockedState).1 = false := by
  have width : Width (condensed blockedState) :=
    MixedRegion.replace_width (limit := 5) (p := boundary) (inside := scope blockedState) blockedWidth
  have exactness : Sat (condensed blockedState) ↔ Sat blockedState :=
    MixedRegion.replace_sat (limit := 5) blockedWidth (selected_part blockedState.1) (local_small blockedState.1)
  apply Bool.eq_false_iff.mpr
  intro trueValue
  apply RegionPeel.Examples.extra_unit_unsat
  exact exactness.mp ((binary_value (s := condensed blockedState) width blocked_raw_empty).mp trueValue)

def pairedPacket (board : CNF Nat) : Packet :=
  ((board,reordered),([label 0,label 1],internal))

theorem unchanged_bound_after_extra_frame (board : CNF Nat) :
    (Separator.casesAt 2 (pairedPacket board).2.1).length *
      (Separator.casesAt 5 (pairedPacket board).2.2).length ≤ 128 := by
  exact tests_bound (p := pairedPacket board) (limit := 5) (by rfl) (by rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion.Examples
