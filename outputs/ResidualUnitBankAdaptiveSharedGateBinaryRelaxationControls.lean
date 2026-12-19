import ResidualUnitBankAdaptiveSharedGateBinaryRelaxation

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation.Controls

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Bits Pins Query regions valueAt)
open TwoTerminal (bits_complete forbidden)
open SharedDenials (prepareEntry read rebuild)

set_option maxHeartbeats 400000
set_option maxRecDepth 1800

/-! The two pinned groups give v = w and w ≠ u.
A separate equality gadget supplies u = v to the prior background. -/
def source : CNF Nat :=
  [[(2,false),(3,true),(5,true)],[(2,false),(3,true),(5,false)],
   [(2,true),(3,false),(5,true)],[(2,true),(3,false),(5,false)],
   [(0,true),(3,false),(4,true)],[(0,true),(3,true),(4,false)],
   [(1,true),(4,true),(2,true)],[(1,true),(4,false),(2,false)],
   [(5,true),(4,false),(2,false)]]

abbrev query : Query := (source,(0,1))
abbrev area : List Nat := [2,3,5,4]
def base := (BinaryCells.snapshot source).1

private theorem base_eq : base = (BinaryCells.snapshot source).1 := rfl
attribute [local irreducible] base

private theorem cut_listed : (0,1) ∈ CrossDenials.pairs source := by decide +kernel
private theorem area_listed : area ∈ regions query := by decide +kernel

private theorem old_learns_eq (b : Bits) (bad : BinaryCells.denied (BinaryCells.seen (source,(2,3))) b = true) :
    forbidden (2,3) b ∈ base := by
  have present : (2,3) ∈ CrossDenials.pairs source := by decide +kernel
  have phase : valueAt b (BinaryCells.record source (2,3)).2.2 = some false := (BinaryCells.fused_cell ..).mpr bad
  have learnt : forbidden (2,3) b ∈ BinaryCells.learned (BinaryCells.record source (2,3)) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr phase⟩)
  rw [base_eq]
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨BinaryCells.record source (2,3),List.mem_map_of_mem present,learnt⟩))

theorem old_eq_rows : ([(2,false),(3,true)] : Clause Nat) ∈ base ∧ ([(2,true),(3,false)] : Clause Nat) ∈ base :=
  ⟨old_learns_eq (true,false) (by decide +kernel),old_learns_eq (false,true) (by decide +kernel)⟩

private theorem old_no_local_conflict : BinaryCells.denied (BinaryCells.seen query) (false,false) = false := by
  decide +kernel

private def yOnly (v : Nat) : Bool := v == 1
private def xWithW (v : Nat) : Bool := (v == 0) || (v == 4)
private def xWithUV (v : Nat) : Bool := (v == 0) || (v == 2) || (v == 3)

private theorem yOnly_model : source.eval yOnly = true := by decide +kernel
private theorem xWithW_model : source.eval xWithW = true := by decide +kernel
private theorem xWithUV_model : source.eval xWithUV = true := by decide +kernel

private theorem extend_other {p : Pins} (ordered : p.1 < p.2) (other : p ≠ (0,1)) :
    ∃ a : Nat → Bool,source.eval a = true ∧ a p.1 = false ∧ a p.2 = false := by
  by_cases withY : p.1 = 1 ∨ p.2 = 1
  · have notX : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      constructor
      · intro hx
        rcases withY with l | r
        · omega
        · exact other (Prod.ext hx r)
      · omega
    by_cases withW : p.1 = 4 ∨ p.2 = 4
    · have loU : p.1 ≠ 2 := by omega
      have hiU : p.2 ≠ 2 := by omega
      have loV : p.1 ≠ 3 := by omega
      have hiV : p.2 ≠ 3 := by omega
      exact ⟨xWithUV,xWithUV_model,
        by simp [xWithUV,notX.1,loU,loV],by simp [xWithUV,notX.2,hiU,hiV]⟩
    · have loW : p.1 ≠ 4 := fun h => withW (.inl h)
      have hiW : p.2 ≠ 4 := fun h => withW (.inr h)
      exact ⟨xWithW,xWithW_model,by simp [xWithW,notX.1,loW],by simp [xWithW,notX.2,hiW]⟩
  · have loY : p.1 ≠ 1 := fun h => withY (.inl h)
    have hiY : p.2 ≠ 1 := fun h => withY (.inr h)
    exact ⟨yOnly,yOnly_model,by simp [yOnly,loY],by simp [yOnly,hiY]⟩

private theorem prior_row_allows_zero {p : Pins} (listed : p ∈ CrossDenials.pairs source) :
    (BinaryCells.learned (BinaryCells.record source p)).eval (fun _ => false) = true := by
  by_cases special : p = (0,1)
  · subst p
    apply (PairPart.emit_eval (0,1) _ _).mpr
    intro rejected
    have conflict := (BinaryCells.fused_cell ..).mp rejected
    rw [old_no_local_conflict] at conflict
    contradiction
  · obtain ⟨a,model,hlo,hhi⟩ := extend_other (CrossDenials.pairs_spec listed).2.2 special
    have has := (PairPart.emit_eval p _ a).mp (BinaryCells.learned_entailed (p := p) model)
    apply (PairPart.emit_eval p _ _).mpr
    rwa [hlo,hhi] at has

private theorem old_model : base.eval (fun _ => false) = true := by
  have small : CrossDenials.smallRows source = [] := by decide +kernel
  rw [base_eq]
  change CNF.eval (fun _ => false) (BinaryCells.background source (BinaryCells.records source)) = true
  rw [BinaryCells.background,small,WidthThreeProjection.dedup_eval,List.nil_append]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨r,there,learnedAt⟩ := List.mem_flatMap.mp hc
  obtain ⟨cut,listed,rfl⟩ := List.mem_map.mp there
  exact (CNF.eval_eq_true_iff ..).mp (prior_row_allows_zero listed) c learnedAt

theorem previous_cell_open : valueAt (false,false) (CrossDenials.mask (base,(0,1))) ≠ some false := by
  have width : ∀ c ∈ base,c.length ≤ 2 := by
    rw [base_eq]
    exact BinaryCells.background_width source (BinaryCells.records source)
  exact (mask_admits width (false,false)).mpr ⟨fun _ => false,old_model,rfl,rfl⟩

private def rawRows : CNF Nat :=
  [[(3,false),(4,true)],[(3,true),(4,false)],[(4,true),(2,true)],[(4,false),(2,false)]]

private theorem raw_core : core query (false,false) = rawRows := by decide +kernel

theorem raw_cell_open : reply query (false,false) ≠ some false := by
  intro no
  apply (reply_refutes ..).mp no
  rw [raw_core]
  exact ⟨fun v => v == 2,by decide +kernel⟩

private theorem raw_in_joint : rawRows ⊆ core (source ++ base,(0,1)) (false,false) := by
  rw [← raw_core]
  exact core_subset (fun _ h => List.mem_append_left _ h) (0,1) (false,false)

private theorem eq_in_joint :
    ([(2,false),(3,true)] : Clause Nat) ∈ core (source ++ base,(0,1)) (false,false) ∧
    ([(2,true),(3,false)] : Clause Nat) ∈ core (source ++ base,(0,1)) (false,false) := by
  have carry : core (base,(0,1)) (false,false) ⊆ core (source ++ base,(0,1)) (false,false) :=
    core_subset (fun _ h => List.mem_append_right _ h) (0,1) (false,false)
  have kept (c : Clause Nat) (hc : c ∈ base)
      (left : (0,false) ∉ c ∧ c.filter (fun l => decide (l ≠ (0,true))) = c)
      (right : (1,false) ∉ c ∧ c.filter (fun l => decide (l ≠ (1,true))) = c)
      (width : c.length ≤ 2) : c ∈ core (base,(0,1)) (false,false) :=
    List.mem_filter.mpr ⟨CNF.mem_restrict.mpr ⟨c,CNF.mem_restrict.mpr ⟨c,hc,left.1,left.2⟩,right.1,right.2⟩,
      decide_eq_true width⟩
  exact ⟨carry (kept _ old_eq_rows.1 (by decide) (by decide) (by decide)),
    carry (kept _ old_eq_rows.2 (by decide) (by decide) (by decide))⟩

theorem joint_cell_refuted : reply (source ++ base,(0,1)) (false,false) = some false := by
  apply (reply_refutes ..).mpr
  rintro ⟨a,model⟩
  have rows := (CNF.eval_eq_true_iff ..).mp model
  have uv := rows _ eq_in_joint.1
  have vu := rows _ eq_in_joint.2
  have vw := rows _ (raw_in_joint (by decide : [(3,false),(4,true)] ∈ rawRows))
  have wv := rows _ (raw_in_joint (by decide : [(3,true),(4,false)] ∈ rawRows))
  have pos := rows _ (raw_in_joint (by decide : [(4,true),(2,true)] ∈ rawRows))
  have neg := rows _ (raw_in_joint (by decide : [(4,false),(2,false)] ∈ rawRows))
  cases u : a 2 <;> cases v : a 3 <;> cases w : a 4 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v,w] at uv vu vw wv pos neg

private theorem stored : BinaryCells.record source (0,1) ∈ records source := List.mem_map_of_mem cut_listed

theorem projected_cell_refuted :
    valueAt (false,false) (CrossDenials.mask ((snapshot source).1,(0,1))) = some false := by
  apply mask_respects_reply stored (false,false)
  rw [← base_eq]
  exact joint_cell_refuted

private def candidateAt (b : Bits) : Bool :=
  let e := prepareEntry query area
  PairPart.witnesses (read e.2.2 b) (PairPart.sampleBank e.2.1 e.1)

private theorem candidate_table :
    candidateAt (false,false) = false ∧ candidateAt (false,true) = true ∧
    candidateAt (true,false) = true ∧ candidateAt (true,true) = true := by decide +kernel

private theorem unclassified_cell :
    valueAt (false,false) (BinaryCells.screen (prepareEntry query area)).2 = none := by decide +kernel

theorem previous_leaves_area : area ∉ (select base (BinaryCells.record source (0,1))).2 := by
  intro picked
  have check := ((BinaryCells.selected_iff stored base area).mp picked).2
  have answer := List.all_eq_true.mp check (false,false) (bits_complete _ _)
  change (if valueAt (false,false) (CrossDenials.mask (base,(0,1))) == some false then true
    else if valueAt (false,false) (BinaryCells.screen (prepareEntry query area)).2 == some true then true
    else candidateAt (false,false)) = true at answer
  simp [previous_cell_open,unclassified_cell,candidate_table.1] at answer

theorem selects_area : area ∈ (select (snapshot source).1 (BinaryCells.record source (0,1))).2 := by
  refine (BinaryCells.selected_iff stored _ area).mpr ⟨area_listed,List.all_eq_true.mpr ?_⟩
  intro b _
  change (if valueAt b (CrossDenials.mask ((snapshot source).1,(0,1))) == some false then true
    else if valueAt b (BinaryCells.screen (prepareEntry query area)).2 == some true then true
    else candidateAt b) = true
  rcases b with ⟨x,y⟩
  cases x <;> cases y
  · rw [projected_cell_refuted]
    rfl
  · rw [candidate_table.2.1]
    split <;> simp
  · rw [candidate_table.2.2.1]
    split <;> simp
  · rw [candidate_table.2.2.2]
    split <;> simp

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation.Controls
