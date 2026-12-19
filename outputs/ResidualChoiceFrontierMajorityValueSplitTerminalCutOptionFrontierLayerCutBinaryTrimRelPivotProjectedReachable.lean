import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBarrierNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL Cslib.Complexity


set_option maxHeartbeats 2000000

def payload (q : Query) : Query := padded (IncidentEquality.LinearImage.transform q)

def fixingRows (q : Query) : Form :=
  [((payload q).2.1,7,7),((payload q).2.2,15,15)]

def image (q : Query) : Query := ((payload q).1 ++ fixingRows q,7,15)

theorem payload_pinned (q : Query) : Pinned (payload q) ↔ Pinned q :=
  (Pivot.pad_pinned _).trans ((mentionTerminals_pinned _).trans (IncidentEquality.LinearImage.transform_exact q))

theorem payload_pins_apart {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (payload q).2.1 ≠ (payload q).2.2 := by
  intro same
  apply apart
  apply IncidentEquality.LinearImage.master_injective
  change Pivot.tag (IncidentEquality.LinearImage.master q.2.1) 0 = Pivot.tag (IncidentEquality.LinearImage.master q.2.2) 0 at same
  unfold Pivot.tag at same
  omega

theorem away_from_pins {q : Query} {x : Nat} (inPayload : x ∈ Pivot.names (payload q).1) :
    x ≠ 7 ∧ x ≠ 15 := by
  obtain ⟨_,_,i,rfl⟩ := Pivot.pad_names inPayload
  have bound := i.isLt
  unfold Pivot.tag
  omega

private theorem payload_high (q : Query) : (payload q).2.1 = Pivot.tag (IncidentEquality.LinearImage.master q.2.1) 0 := rfl

private theorem payload_low (q : Query) : (payload q).2.2 = Pivot.tag (IncidentEquality.LinearImage.master q.2.2) 0 := rfl

private theorem root_away (v : Nat) : Pivot.tag v 0 ≠ 7 ∧ Pivot.tag v 0 ≠ 15 := by
  unfold Pivot.tag
  omega

theorem payload_endpoints_away (q : Query) :
    ((payload q).2.1 ≠ 7 ∧ (payload q).2.1 ≠ 15) ∧
    ((payload q).2.2 ≠ 7 ∧ (payload q).2.2 ≠ 15) :=
  ⟨root_away _,root_away _⟩

private theorem outside {q : Query} {r : Triple} (used : r ∈ (payload q).1) {x : Nat}
    (inRow : x ∈ Pivot.rowNames r) : x ≠ 7 ∧ x ≠ 15 :=
  away_from_pins (List.mem_flatMap.mpr ⟨r,used,inRow⟩)

private theorem rename_names (g : Nat → Nat) (r : Triple) :
    Pivot.rowNames (Pivot.rename g r) = (Pivot.rowNames r).map g := rfl

private theorem tag_injective (v : Nat) : Function.Injective (Pivot.tag v) := by
  intro i j h
  unfold Pivot.tag at h
  omega

private theorem roots_injective : Function.Injective (fun v => Pivot.tag v 0) := by
  intro i j h
  change Pivot.tag i 0 = Pivot.tag j 0 at h
  unfold Pivot.tag at h
  omega

private theorem nodup_rename {r : Triple} {g : Nat → Nat} (inj : Function.Injective g)
    (unique : (Pivot.rowNames r).Nodup) : (Pivot.rowNames (Pivot.rename g r)).Nodup :=
  rename_names g r ▸ (List.nodup_map_iff_inj_on unique).mpr (fun _ _ _ _ same => inj same)

private theorem cycle_distinct : ∀ r ∈ Pivot.cycle,(Pivot.rowNames r).Nodup := by decide

private theorem payload_row_shape {q : Query} {r : Triple} (used : r ∈ (payload q).1) :
    (Pivot.rowNames r).Nodup ∨ (r.1 = r.2.1 ∧ r.1 = r.2.2) := by
  change r ∈ (Pivot.padRows (mentionTerminals (IncidentEquality.LinearImage.transform q)).1) at used
  rcases List.mem_append.mp used with roots | blocks
  · obtain ⟨s,found,rfl⟩ := List.mem_map.mp roots
    rcases List.mem_append.mp found with source | tautology
    · exact Or.inl (nodup_rename roots_injective ((IncidentEquality.LinearImage.expanded_linear q.1).1 _ source))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at tautology
      rcases tautology with rfl | rfl <;> exact Or.inr ⟨rfl,rfl⟩
  · obtain ⟨v,_,found⟩ := List.mem_flatMap.mp blocks
    obtain ⟨s,inCycle,rfl⟩ := List.mem_map.mp found
    exact Or.inl (nodup_rename (tag_injective v) (cycle_distinct s inCycle))

private theorem clean_colour {x : Nat} (away : x ≠ 7 ∧ x ≠ 15) :
    Anchors.colour (Separator.GroundRows.anchorState (7,15)) x = none := by
  simp [Anchors.colour,Separator.GroundRows.anchorState,Anchors.empty_connected,Ne.symm away.1,Ne.symm away.2]

private theorem not_implied {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) :
    Anchors.implied (Separator.GroundRows.anchorState (7,15)) (x,y,z) = false := by
  change (Merge.connected [] x y || Merge.connected [] x z) = false
  simp [Bool.eq_false_iff,Bool.or_eq_true,Anchors.empty_connected,xy,xz]

private theorem clean_report {x y z : Nat} (shape : (Pivot.rowNames (x,y,z)).Nodup)
    (hx : x ≠ 7 ∧ x ≠ 15) (hy : y ≠ 7 ∧ y ≠ 15) (hz : z ≠ 7 ∧ z ≠ 15) :
    Separator.GroundRows.rowReport (7,15) (x,y,z) = none := by
  have neq : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simpa [Pivot.rowNames,List.nodup_cons,not_or,and_assoc] using shape
  obtain ⟨xy,xz,yz⟩ := neq
  have f : Separator.GroundRows.rowFormula (7,15) (x,y,z) = Anchors.rowCNF (x,y,z) := by
    simp [Separator.GroundRows.rowFormula,Anchors.rowResidual,not_implied xy xz,
      Anchors.rowCNF,Anchors.clauseResidual,
      clean_colour hx,clean_colour hy,clean_colour hz,xy,xz,yz]
  have wide : Anchors.narrow (Anchors.rowCNF (x,y,z)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (by decide : ¬ 3 ≤ 2) (Anchors.narrow_exact.mp yes _ List.mem_cons_self)
  rw [Separator.GroundRows.rowReport,f,wide]
  rfl

private theorem trivial_report (x : Nat) : Separator.GroundRows.rowReport (7,15) (x,x,x) = some [] := by
  simp [Separator.GroundRows.rowReport,Separator.GroundRows.rowFormula,Anchors.rowResidual,Anchors.implied,Separator.GroundRows.anchorState,
    Anchors.empty_connected,Anchors.narrow]

theorem payload_reports {q : Query} {r : Triple} (used : r ∈ (payload q).1) :
    Separator.GroundRows.rowReport (7,15) r = none ∨ (Separator.GroundRows.rowReport (7,15) r = some [] ∧ ∀ a, rowHolds r a) := by
  obtain ⟨x,y,z⟩ := r
  rcases payload_row_shape used with distinct | ⟨hy,hz⟩
  · exact Or.inl (clean_report distinct (outside used (by simp [Pivot.rowNames]))
      (outside used (by simp [Pivot.rowNames])) (outside used (by simp [Pivot.rowNames])))
  · change x = y at hy
    change x = z at hz
    subst y
    subst z
    exact Or.inr ⟨trivial_report x,fun _ => Or.inl rfl⟩

private theorem fixing_reports {x : Nat} (away : x ≠ 7 ∧ x ≠ 15) :
    Separator.GroundRows.rowReport (7,15) (x,7,7) = some [[(x,true)]] ∧
    Separator.GroundRows.rowReport (7,15) (x,15,15) = some [[(x,false)]] := by
  have unset := clean_colour away
  have high : Anchors.colour (Separator.GroundRows.anchorState (7,15)) 7 = some true := by decide
  have low : Anchors.colour (Separator.GroundRows.anchorState (7,15)) 15 = some false := by decide
  have trueForm : Separator.GroundRows.rowFormula (7,15) (x,7,7) = [[(x,true)]] := by
    simp [Separator.GroundRows.rowFormula,Anchors.rowResidual,not_implied away.1 away.1,
      Anchors.rowCNF,Anchors.clauseResidual,unset,high]
  have falseForm : Separator.GroundRows.rowFormula (7,15) (x,15,15) = [[(x,false)]] := by
    simp [Separator.GroundRows.rowFormula,Anchors.rowResidual,not_implied away.2 away.2,
      Anchors.rowCNF,Anchors.clauseResidual,unset,low]
  constructor
  · rw [Separator.GroundRows.rowReport,trueForm]
    rfl
  · rw [Separator.GroundRows.rowReport,falseForm]
    rfl

def keptRows (q : Query) : Form :=
  (payload q).1.filter fun r => (Separator.GroundRows.rowReport (7,15) r).isNone

theorem initialized_raw (q : Query) : (initial (image q)).2 = keptRows q := by
  have high := (fixing_reports ((payload_high q).symm ▸ root_away (IncidentEquality.LinearImage.master q.2.1))).1
  have low := (fixing_reports ((payload_low q).symm ▸ root_away (IncidentEquality.LinearImage.master q.2.2))).2
  change ((payload q).1 ++ fixingRows q).filter (fun r => (Separator.GroundRows.rowReport (7,15) r).isNone) = _
  simp [keptRows, fixingRows,List.filter_append,high,low]

private theorem no_seed {q : Query} : (payload q).1.flatMap (rowSeed (7,15)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c used
  obtain ⟨r,listed,inside⟩ := List.mem_flatMap.mp used
  rcases payload_reports listed with wide | ⟨empty,_⟩ <;> simp_all [rowSeed]

theorem initialized_board (q : Query) :
    (initial (image q)).1 =
      Separator.PatternGuard.units [7,15] [true,false] ++ (mixedPins (payload q)).1 := by
  have high := (fixing_reports ((payload_high q).symm ▸ root_away (IncidentEquality.LinearImage.master q.2.1))).1
  have low := (fixing_reports ((payload_low q).symm ▸ root_away (IncidentEquality.LinearImage.master q.2.2))).2
  change seed (image q) = _
  simp [seed,image,fixingRows,List.flatMap_append,no_seed,rowSeed,high,low,mixedPins,Separator.PatternGuard.units]

theorem initialized_board_exact (q : Query) (a : Nat → Bool) :
    (initial (image q)).1.eval a = true ↔
      (a 7 = true ∧ a 15 = false) ∧ (mixedPins (payload q)).1.eval a = true := by
  rw [initialized_board,CNF.eval_append,Bool.and_eq_true,Separator.PatternGuard.units_exact a rfl]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  exact and_congr (and_congr eq_comm eq_comm) Iff.rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable
