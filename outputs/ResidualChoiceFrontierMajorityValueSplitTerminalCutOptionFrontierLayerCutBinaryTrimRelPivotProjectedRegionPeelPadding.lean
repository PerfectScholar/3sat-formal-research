import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeelNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedReachableNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel.Padding

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

set_option maxHeartbeats 2450000
attribute [local irreducible] Projected.core RegionPeel.core

def roots (q : Query) : Form :=
  (IncidentEquality.LinearImage.transform q).1.map (Pivot.rename (fun x => Pivot.tag x 0))

def owners (q : Query) : List Nat :=
  Pivot.names (mentionTerminals (IncidentEquality.LinearImage.transform q)).1

def inputState (q : Query) : State := (Projected.normalize (Reachable.image q)).1

def privateNames (v : Nat) : List Nat := [1,2,3,4,5,6].map (Pivot.tag v)

private theorem name_slots {v x : Nat} (inside : x ∈ privateNames v) :
    ∃ i, 1 ≤ i ∧ i < 7 ∧ x = Pivot.tag v i := by
  obtain ⟨i,used,rfl⟩ := List.mem_map.mp inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  exact ⟨i,by omega,by omega,rfl⟩

private theorem tagged_private (v : Nat) {i : Nat} (positive : 1 ≤ i) (small : i < 7) :
    Pivot.tag v i ∈ privateNames v := by
  apply List.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem root_not_private (v w : Nat) : Pivot.tag w 0 ∉ privateNames v := by
  intro used
  obtain ⟨i,pos,small,same⟩ := name_slots used
  unfold Pivot.tag at same
  omega

private theorem stable_owner {v w i : Nat} (small : i < 7)
    (privateOwned : Pivot.tag w i ∈ privateNames v) : w = v := by
  obtain ⟨j,_,jb,same⟩ := name_slots privateOwned
  unfold Pivot.tag at same
  omega

private theorem names_small {t : Triple} (cycle : t ∈ Pivot.cycle)
    {i : Nat} (atName : i ∈ Pivot.rowNames t) : i < 7 := by
  have test : (Pivot.names Pivot.cycle).all (fun x => Decidable.decide (x < 7)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp test i (List.mem_flatMap.mpr ⟨t,cycle,atName⟩))

private theorem each_cycle_touches (v : Nat) {t : Triple} (cycle : t ∈ Pivot.cycle) :
    Ports.touches (privateNames v) (Pivot.rename (Pivot.tag v) t) = true := by
  have occurs : ∀ r ∈ Pivot.cycle, ∃ k ∈ Pivot.rowNames r,1 ≤ k := by decide +kernel
  obtain ⟨i,inside,positive⟩ := occurs t cycle
  exact (Ports.touches_exact ..).mpr ⟨Pivot.tag v i,List.mem_map_of_mem inside,
    tagged_private v positive (names_small cycle inside)⟩

private theorem raw_split {q : Query} {r : Triple} (present : r ∈ (Reachable.payload q).1) :
    (∃ t ∈ (mentionTerminals (IncidentEquality.LinearImage.transform q)).1,
      Pivot.rename (fun x => Pivot.tag x 0) t = r) ∨
    (∃ v ∈ owners q, ∃ t ∈ Pivot.cycle,Pivot.rename (Pivot.tag v) t = r) := by
  change r ∈ Pivot.padRows (mentionTerminals (IncidentEquality.LinearImage.transform q)).1 at present
  rcases List.mem_append.mp present with orig | added
  · exact Or.inl (List.mem_map.mp orig)
  · obtain ⟨v,active,used⟩ := List.mem_flatMap.mp added
    obtain ⟨t,live,same⟩ := List.mem_map.mp used
    exact Or.inr ⟨v,active,t,live,same⟩

private theorem input_raw_uses_payload {q : Query} (apart : q.2.1 ≠ q.2.2) {r : Triple}
    (present : r ∈ (inputState q).2) : r ∈ (Reachable.payload q).1 := by
  rw [inputState,(Reachable.normalized_shape apart).1] at present
  exact (List.mem_filter.mp present).1

private theorem off_seed_var (q : Query) (v : Nat) :
    ∀ x ∈ (initial (Reachable.image q)).1.vars,x ∉ privateNames v := by
  intro x present privateX
  obtain ⟨r,used,bit,label⟩ := CNF.mem_vars.mp present
  rw [Reachable.initialized_board] at used
  change r ∈ ([[(7,true)],[(15,false)],[((Reachable.payload q).2.1,true)],
    [((Reachable.payload q).2.2,false)]] : CNF Nat) at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · have same : x = 7 := congrArg Prod.fst (List.mem_singleton.mp label)
    obtain ⟨i,lo,hi,eq⟩ := name_slots privateX
    unfold Pivot.tag at eq
    omega
  · have same : x = 15 := congrArg Prod.fst (List.mem_singleton.mp label)
    obtain ⟨i,lo,hi,eq⟩ := name_slots privateX
    unfold Pivot.tag at eq
    omega
  · have same : x = Pivot.tag (IncidentEquality.LinearImage.master q.2.1) 0 :=
      congrArg Prod.fst (List.mem_singleton.mp label)
    exact root_not_private _ _ (same ▸ privateX)
  · have same : x = Pivot.tag (IncidentEquality.LinearImage.master q.2.2) 0 :=
      congrArg Prod.fst (List.mem_singleton.mp label)
    exact root_not_private _ _ (same ▸ privateX)

theorem board_avoids_cycle (q : Query) (v : Nat) :
    ∀ x ∈ (inputState q).1.vars,x ∉ privateNames v := by
  intro x present
  obtain ⟨r,used,bit,label⟩ := CNF.mem_vars.mp present
  change r ∈ (Projected.core (initial (Reachable.image q))).1.1 at used
  obtain ⟨_,past,_⟩ := Projected.core_history (initial_width (Reachable.image q))
  have fromSeed := Projected.history_labels past (List.mem_flatten.mpr ⟨r,used,label⟩)
  obtain ⟨old,h,seen⟩ := List.mem_flatten.mp fromSeed
  exact off_seed_var q v x (CNF.mem_vars.mpr ⟨old,h,bit,seen⟩)

private theorem scope_closed {q : Query} (apart : q.2.1 ≠ q.2.2) (v : Nat) :
    Ports.Closed (inputState q).2 (Pivot.tag v 0,Pivot.tag v 0) (privateNames v) := by
  intro r isLocal x inRow
  obtain ⟨present,touch⟩ := List.mem_filter.mp isLocal
  obtain ⟨y,there,isInside⟩ := (Ports.touches_exact ..).mp touch
  rcases raw_split (input_raw_uses_payload apart present) with ⟨t,_,rfl⟩ | ⟨w,_,t,cycle,rfl⟩
  · change y ∈ (Pivot.rowNames t).map (fun z => Pivot.tag z 0) at there
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp there
    exact (root_not_private _ _ isInside).elim
  · change y ∈ (Pivot.rowNames t).map (Pivot.tag w) at there
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp there
    have owner := stable_owner (names_small cycle hk) isInside
    subst w
    change x ∈ (Pivot.rowNames t).map (Pivot.tag v) at inRow
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inRow
    by_cases zero : i = 0
    · exact .inr (.inl (by simp [zero]))
    · exact .inl (tagged_private v (by omega) (names_small cycle hi))

private theorem root_listed {q : Query} (apart : q.2.1 ≠ q.2.2)
    {v : Nat} (active : v ∈ owners q) : Pivot.tag v 0 ∈ Projected.keys (inputState q) := by
  let t := Pivot.rename (Pivot.tag v) (0,6,1)
  have cycle : ((0,6,1) : Triple) ∈ Pivot.cycle := by decide
  have payload : t ∈ (Reachable.payload q).1 :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,active,List.mem_map_of_mem cycle⟩)
  have live : t ∈ Reachable.keptRows q := by
    rcases Reachable.payload_reports payload with raw | ⟨_,taut⟩
    · exact List.mem_filter.mpr ⟨payload,by simp [raw]⟩
    · have bad := taut (fun x => x == Pivot.tag v 0)
      change (Pivot.tag v 0 == Pivot.tag v 0) = (Pivot.tag v 6 == Pivot.tag v 0) ∨
        (Pivot.tag v 0 == Pivot.tag v 0) = (Pivot.tag v 1 == Pivot.tag v 0) at bad
      have ne6 : Pivot.tag v 6 ≠ Pivot.tag v 0 := by unfold Pivot.tag; omega
      have ne1 : Pivot.tag v 1 ≠ Pivot.tag v 0 := by unfold Pivot.tag; omega
      simp [ne6,ne1] at bad
  have present : t ∈ (inputState q).2 := by
    rw [inputState,(Reachable.normalized_shape apart).1]
    exact live
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨t,present,by simp [t,Pivot.rowNames,Pivot.rename]⟩))

theorem owner_erased {q : Query} (apart : q.2.1 ≠ q.2.2) {v : Nat} (active : v ∈ owners q) :
    Ports.body (RegionPeel.normalize 6 (Reachable.image q)).2 (privateNames v) = [] := by
  change Ports.body (RegionPeel.core 6 (inputState q)).2 (privateNames v) = []
  have root := root_listed apart active
  exact core_clears_region (s := inputState q) (portPairs_exact.mpr ⟨root,root⟩) (root_not_private _ _)
    (root_not_private _ _) (board_avoids_cycle q v) (scope_closed apart v)
    (by simp [privateNames]) (.inl rfl)

theorem each_marker_erased {q : Query} (apart : q.2.1 ≠ q.2.2) {v : Nat} (active : v ∈ owners q)
    {t : Triple} (cycle : t ∈ Pivot.cycle) :
    Pivot.rename (Pivot.tag v) t ∉ (RegionPeel.normalize 6 (Reachable.image q)).2 := by
  intro present
  have listed : Pivot.rename (Pivot.tag v) t ∈
      Ports.body (RegionPeel.normalize 6 (Reachable.image q)).2 (privateNames v) :=
    List.mem_filter.mpr ⟨present,each_cycle_touches v cycle⟩
  rw [owner_erased apart active] at listed
  exact List.not_mem_nil listed


def terminalRows (q : Query) : Form :=
  let h := (Reachable.payload q).2.1
  let l := (Reachable.payload q).2.2
  [(h,h,h),(l,l,l)]

private theorem layout (q : Query) :
    (Reachable.payload q).1 = (roots q ++ terminalRows q) ++ (owners q).flatMap Pivot.block := by
  simp [Reachable.payload,padded,Pivot.pad,Pivot.padRows,mentionTerminals,roots,terminalRows,owners,
    Pivot.rename,List.map_append]

private theorem terminal_report (x : Nat) :
    Separator.GroundRows.rowReport (7,15) (x,x,x) = some [] := by
  simp [Separator.GroundRows.rowReport,Separator.GroundRows.rowFormula,Anchors.rowResidual,Anchors.implied,
    Separator.GroundRows.anchorState,Anchors.empty_connected,Anchors.narrow]

theorem remaining_sublist {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (RegionPeel.normalize 6 (Reachable.image q)).2.Sublist (roots q) := by
  let out := (RegionPeel.normalize 6 (Reachable.image q)).2
  have raw : (inputState q).2 = Reachable.keptRows q := (Reachable.normalized_shape apart).1
  have through : out.Sublist (inputState q).2 := core_rows 6 (inputState q)
  rw [raw] at through
  have whole : out.Sublist (Reachable.payload q).1 := through.trans List.filter_sublist
  rw [layout] at whole
  have onlyRoots : out.Sublist (roots q ++ terminalRows q) := by
    apply List.Sublist.of_sublist_append_left _ whole
    intro r yes inMarkers
    obtain ⟨v,owner,marker⟩ := List.mem_flatMap.mp inMarkers
    obtain ⟨t,inCycle,rfl⟩ := List.mem_map.mp marker
    exact each_marker_erased apart owner inCycle yes
  apply List.Sublist.of_sublist_append_left _ onlyRoots
  intro r yes inPins
  have shape := (List.mem_filter.mp (through.subset yes)).2
  simp only [terminalRows,List.mem_cons,List.not_mem_nil,or_false] at inPins
  rcases inPins with rfl | rfl <;> simp [terminal_report] at shape

theorem remaining_count {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (RegionPeel.normalize 6 (Reachable.image q)).2.length ≤ 19*q.1.length := by
  have smaller := (remaining_sublist apart).length_le
  rw [roots,List.length_map,IncidentEquality.LinearImage.transform,IncidentEquality.LinearImage.expanded_size] at smaller
  exact smaller

theorem image_pipeline_exact (q : Query) :
    Sat (RegionPeel.normalize 6 (Reachable.image q)) ↔ Pinned q :=
  (RegionPeel.normalize_exact 6 _).trans (Reachable.image_pinned q)

theorem image_pipeline_poly :
    ComputableInPolyTime (fun q => RegionPeel.normalize 6 (Reachable.image q)) encQuery
      (encPair encCNF SignedSharing.encForm) :=
  (RegionPeel.normalize_poly 6).comp Reachable.image_poly

theorem all_reduction_images (q : Query) :
    (RegionPeel.core 6 (Reachable.reductionOutput q)).2.Sublist
      (roots (Reachable.distinctInput q)) ∧
    (Sat (RegionPeel.core 6 (Reachable.reductionOutput q)) ↔ Pinned q) := by
  refine ⟨?_,(RegionPeel.core_sat 6 _).trans (Reachable.reductionOutput_exact q)⟩
  change (RegionPeel.normalize 6 (Reachable.image (Reachable.distinctInput q))).2.Sublist _
  exact remaining_sublist (Reachable.distinctInput_apart q)

theorem settles_empty_image {q : Query} (empty : q.1 = []) (apart : q.2.1 ≠ q.2.2) (cap : Nat) :
    RegionPeel.solve 6 cap (Reachable.image q) = some true := by
  have emptyRows : (RegionPeel.normalize 6 (Reachable.image q)).2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    have bounded := remaining_count apart
    rw [empty,List.length_nil,Nat.mul_zero] at bounded
    omega
  have fin : ∃ b,RegionPeel.solve 6 cap (Reachable.image q) = some b := by
    exact ⟨TwoSAT.solve (RegionPeel.normalize 6 (Reachable.image q)).1,
      by simp [RegionPeel.solve,emptyRows]⟩
  obtain ⟨b,out⟩ := fin
  have prep : Pinned q := ⟨fun v => v == q.2.1,by simp [Source,empty],by simp,by simp [apart.symm]⟩
  have val := (RegionPeel.solve_sound out).mpr ((Reachable.image_pinned q).mpr prep)
  rw [val] at out
  exact out
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel.Padding
