import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedReachableRun

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL

set_option maxHeartbeats 1800000

def firstCycleRow (q : Query) : Triple :=
  Pivot.rename (Pivot.tag (IncidentEquality.LinearImage.transform q).2.1) (0,6,1)

theorem first_cycle_listed (q : Query) : firstCycleRow q ∈ (payload q).1 := by
  let u := IncidentEquality.LinearImage.transform q
  let v := u.2.1
  have rootRow : (v,v,v) ∈ (mentionTerminals u).1 :=
    List.mem_append_right _ (by simp [v])
  have owner : v ∈ Pivot.names (mentionTerminals u).1 :=
    List.mem_flatMap.mpr ⟨_,rootRow,by simp [Pivot.rowNames]⟩
  have localRow : ((0,6,1) : Triple) ∈ Pivot.cycle := by decide
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,owner,List.mem_map_of_mem localRow⟩)

theorem first_cycle_stays (q : Query) : firstCycleRow q ∈ keptRows q := by
  have used := first_cycle_listed q
  rcases payload_reports used with wide | ⟨_,taut⟩
  · exact List.mem_filter.mpr ⟨used,by simp [wide]⟩
  · have conflict := taut (fun n => n == (payload q).2.1)
    let v := (IncidentEquality.LinearImage.transform q).2.1
    change (Pivot.tag v 0 == Pivot.tag v 0) = (Pivot.tag v 6 == Pivot.tag v 0) ∨
      (Pivot.tag v 0 == Pivot.tag v 0) = (Pivot.tag v 1 == Pivot.tag v 0) at conflict
    have left : Pivot.tag v 6 ≠ Pivot.tag v 0 := by unfold Pivot.tag; omega
    have right : Pivot.tag v 1 ≠ Pivot.tag v 0 := by unfold Pivot.tag; omega
    simp [left,right] at conflict

theorem normalized_nonempty {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (normalize (image q)).1.2 ≠ [] := by
  rw [(normalized_shape apart).1]
  intro empty
  exact List.not_mem_nil (empty ▸ first_cycle_stays q)

private theorem centre_grounding {x y z lo : Nat}
    (awayY : y ≠ x ∧ y ≠ lo) (awayZ : z ≠ x ∧ z ≠ lo) (different : y ≠ z) :
    Separator.GroundRows.rowReport (x,lo) (x,y,z) = some [[(y,true),(z,true)]] := by
  let pins := Separator.GroundRows.anchorState (x,lo)
  have high : Anchors.colour pins x = some true := by
    simp [pins,Anchors.colour,Separator.GroundRows.anchorState,Anchors.empty_connected]
  have yNone : Anchors.colour pins y = none := by
    simp [pins,Anchors.colour,Separator.GroundRows.anchorState,Anchors.empty_connected,
      Ne.symm awayY.1,Ne.symm awayY.2]
  have zNone : Anchors.colour pins z = none := by
    simp [pins,Anchors.colour,Separator.GroundRows.anchorState,Anchors.empty_connected,
      Ne.symm awayZ.1,Ne.symm awayZ.2]
  have impliedFalse : Anchors.implied pins (x,y,z) = false := by
    change (Merge.connected [] x y || Merge.connected [] x z) = false
    simp [Bool.eq_false_iff,Bool.or_eq_true,Anchors.empty_connected,Ne.symm awayY.1,Ne.symm awayZ.1]
  have form : Separator.GroundRows.rowFormula (x,lo) (x,y,z) = [[(y,true),(z,true)]] := by
    change ((Anchors.rowResidual pins (x,y,z)).map List.dedup) = _
    simp [Anchors.rowResidual,impliedFalse,Anchors.rowCNF,Anchors.clauseResidual,high,yNone,zNone,different]
  rw [Separator.GroundRows.rowReport,form]
  rfl

theorem direct_report (q : Query) :
    Separator.GroundRows.rowReport (payload q).2 (firstCycleRow q) =
      some [[((firstCycleRow q).2.1,true),((firstCycleRow q).2.2,true)]] := by
  let v := (IncidentEquality.LinearImage.transform q).2.1
  let w := (IncidentEquality.LinearImage.transform q).2.2
  change Separator.GroundRows.rowReport (Pivot.tag v 0,Pivot.tag w 0)
    (Pivot.tag v 0,Pivot.tag v 6,Pivot.tag v 1) = some [[(Pivot.tag v 6,true),(Pivot.tag v 1,true)]]
  apply centre_grounding <;> unfold Pivot.tag <;> omega

theorem grounding_contrast {q : Query} (apart : q.2.1 ≠ q.2.2) :
    firstCycleRow q ∉ (initial (payload q)).2 ∧ firstCycleRow q ∈ (normalize (image q)).1.2 := by
  refine ⟨?_,(normalized_shape apart).1.symm ▸ first_cycle_stays q⟩
  intro retained
  have check := (List.mem_filter.mp retained).2
  rw [direct_report q] at check
  contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable
