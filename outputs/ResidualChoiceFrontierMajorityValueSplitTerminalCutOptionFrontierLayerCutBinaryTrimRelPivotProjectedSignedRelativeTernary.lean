import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedRelativeResidual

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry

open Cslib.Logic.PL
open SignedSharing (Triple Form)
open IncidentEquality.LinearImage (master expanded)
open CommonQuotient (lookup)

set_option maxHeartbeats 1400000
attribute [local irreducible] prepared buildPlan reduce decide

private theorem cycle_small {t : Triple} (live : t ∈ Pivot.cycle) {v : Nat}
    (used : v ∈ Pivot.rowNames t) : v < 7 := by
  have table : ∀ x ∈ Pivot.names Pivot.cycle,x < 7 := by decide
  exact table v (List.mem_flatMap.mpr ⟨t,live,used⟩)

private theorem same_layout (g : Nat → Nat) (r : Triple) :
    Pivot.rowNames (Pivot.rename g r) = (Pivot.rowNames r).map g := rfl

private theorem renamed_nodup (g : Nat → Nat) (r : Triple) (inj : Function.Injective g)
    (distinct : (Pivot.rowNames r).Nodup) : (Pivot.rowNames (Pivot.rename g r)).Nodup := by
  rw [same_layout]
  exact (List.nodup_map_iff_inj_on distinct).mpr fun _ _ _ _ eq => inj eq

private theorem fixed_tautology (name : Nat) :
    Separator.GroundRows.rowReport (7,15) (name,name,name) = some [] := by
  simp [Separator.GroundRows.rowReport,Separator.GroundRows.rowFormula,Anchors.rowResidual,
    Anchors.implied,Separator.GroundRows.anchorState,Anchors.empty_connected,Anchors.narrow]

theorem raw_structure {q : Query} (apart : q.2.1 ≠ q.2.2) {r : Triple} (used : r ∈ (prepared q).2) :
    (Pivot.rowNames r).Nodup ∧ ¬ (high q ∈ Pivot.rowNames r ∧ low q ∈ Pivot.rowNames r) := by
  rw [(prepared_shape apart).1] at used
  obtain ⟨before,kept⟩ := List.mem_filter.mp used
  let f := (mentionTerminals (IncidentEquality.LinearImage.transform q)).1
  change r ∈ Pivot.padRows f at before
  rcases List.mem_append.mp before with main | attached
  · obtain ⟨t,live,rfl⟩ := List.mem_map.mp main
    have inOriginal : t ∈ expanded q.1 := by
      change t ∈ expanded q.1 ++ [(master q.2.1,master q.2.1,master q.2.1),
        (master q.2.2,master q.2.2,master q.2.2)] at live
      rcases List.mem_append.mp live with original | pinRow
      · exact original
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at pinRow
        rcases pinRow with rfl | rfl <;> simp [Pivot.rename,fixed_tautology] at kept
    have rootInject : Function.Injective (fun n : Nat => Pivot.tag n 0) := by
      intro x y eq
      change 8*x+0 = 8*y+0 at eq
      omega
    refine ⟨renamed_nodup _ _ rootInject ((IncidentEquality.LinearImage.expanded_linear _).1 _ inOriginal),?_⟩
    intro ⟨hx,hy⟩
    have rootPreimage {x : Nat}
        (usedName : Pivot.tag (master x) 0 ∈ Pivot.rowNames (Pivot.rename (fun v => Pivot.tag v 0) t)) :
        master x ∈ Pivot.rowNames t := by
      rw [same_layout] at usedName
      obtain ⟨z,present,equal⟩ := List.mem_map.mp usedName
      exact rootInject equal ▸ present
    exact apart (IncidentEquality.LinearImage.expanded_at_most_one_master inOriginal
      (rootPreimage (x := q.2.1) hx) (rootPreimage (x := q.2.2) hy))
  · obtain ⟨owner,_,inBlock⟩ := List.mem_flatMap.mp attached
    obtain ⟨t,cycle,rfl⟩ := List.mem_map.mp inBlock
    have unique : ∀ t ∈ Pivot.cycle,(Pivot.rowNames t).Nodup := by decide
    have inject : Function.Injective (Pivot.tag owner) := by
      intro x y eq
      unfold Pivot.tag at eq
      omega
    refine ⟨renamed_nodup _ _ inject (unique t cycle),?_⟩
    intro ⟨hx,hy⟩
    have rootOwner {x : Nat} (listed :
        Pivot.tag (master x) 0 ∈ Pivot.rowNames (Pivot.rename (Pivot.tag owner) t)) :
        owner = master x := by
      rw [same_layout] at listed
      obtain ⟨k,live,equal⟩ := List.mem_map.mp listed
      have small := cycle_small cycle live
      unfold Pivot.tag at equal
      omega
    exact apart (IncidentEquality.LinearImage.master_injective
      ((rootOwner (x := q.2.1) hx).symm.trans (rootOwner (x := q.2.2) hy)))

private theorem listed_key {s : State} {r : Triple} (used : r ∈ s.2)
    {x : Nat} (named : x ∈ Pivot.rowNames r) : x ∈ keys s :=
  List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,used,named⟩))

theorem row_representatives_distinct {q : Query} (apart : q.2.1 ≠ q.2.2)
    {r : Triple} (used : r ∈ (prepared q).2) :
    ((Pivot.rowNames r).map fun x => (substitution (prepared q) x).1).Nodup := by
  obtain ⟨unique,avoids⟩ := raw_structure apart used
  apply (List.nodup_map_iff_inj_on unique).mpr
  intro x atX y atY equal
  by_contra diff
  have same := (class_exact (prepared_width q) (listed_key used atX) (listed_key used atY)).mp equal
  rcases only_paired_names_share apart diff same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact avoids ⟨atX,atY⟩
  · exact avoids ⟨atY,atX⟩

theorem misses_ternary {q : Query} (apart : q.2.1 ≠ q.2.2) : decide (prepared q) = none := by
  have listed : Reachable.firstCycleRow q ∈ (prepared q).2 := by
    rw [(prepared_shape apart).1]
    exact Reachable.first_cycle_stays q
  have distinct := row_representatives_distinct apart listed
  cases result : decide (prepared q) with
  | none => rfl
  | some b =>
    have offered : (decide (prepared q)).isSome = true := by rw [result]; rfl
    have repeats := (decides_iff (prepared_width q)).mp offered _ listed
    rw [Shares] at repeats
    simp only [Pivot.rowNames,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
    exact (repeats.elim distinct.1.1 (fun h => h.elim distinct.1.2 distinct.2.1)).elim

private theorem contract_cat (p : CommonQuotient.Plan) (f g : CNF Nat) :
    contract p (f ++ g) = contract p f ++ contract p g := by
  simp only [contract,SignedPropagationSubstitution.rewrite,HornPair.clean,List.map_append,List.filter_append]

theorem output_raw_only {q : Query} (apart : q.2.1 ≠ q.2.2) :
    reduce (prepared q) =
      contract (buildPlan (prepared q)) ((prepared q).2.flatMap Anchors.rowCNF) := by
  unfold reduce formula
  rw [contract_cat]
  change Board.normalized (prepared q) ++ _ = _
  rw [signed_board_empty apart]
  rfl

private theorem contracted_raw_width {rs : Form} (p : CommonQuotient.Plan)
    (all : ∀ r ∈ rs,((Pivot.rowNames r).map fun x => (lookup p x).1).Nodup) :
    ∀ c ∈ contract p (rs.flatMap Anchors.rowCNF),c.length = 3 := by
  intro c visible
  obtain ⟨mapped,kept,rfl⟩ := List.mem_map.mp visible
  obtain ⟨old,original,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
  obtain ⟨r,used,inRow⟩ := List.mem_flatMap.mp original
  let ρ := SignedPropagationSubstitution.rename (lookup p)
  have vars : ((old.map ρ).map Prod.fst).Nodup := by
    have distinct := all r used
    simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at inRow
    rcases inRow with rfl | rfl <;> exact distinct
  have unique : (old.map ρ).Nodup := List.Nodup.of_map Prod.fst vars
  change (old.map ρ).dedup.length = 3
  rw [List.dedup_eq_self.mpr unique,List.length_map]
  simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at inRow
  rcases inRow with rfl | rfl <;> rfl

theorem output_only_ternary {q : Query} (apart : q.2.1 ≠ q.2.2) :
    ∀ c ∈ reduce (prepared q),c.length = 3 := by
  rw [output_raw_only apart]
  exact contracted_raw_width _ (fun _ used => row_representatives_distinct apart used)

theorem output_nonempty {q : Query} (apart : q.2.1 ≠ q.2.2) : reduce (prepared q) ≠ [] := by
  intro contrary
  have no := misses_ternary apart
  unfold decide at no
  rw [contrary] at no
  exact (by decide : TwoTerminal.finishBinary [] ≠ none) no

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry
