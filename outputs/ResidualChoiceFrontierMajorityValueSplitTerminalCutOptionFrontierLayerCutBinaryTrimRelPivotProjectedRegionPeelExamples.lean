import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeelNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel.Examples

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL

def label (v : Nat) : Nat := 10 + 2*v

def reordered : Form := Pivot.cycle.reverse.map (Pivot.rename label)

def openState : State := ([[(10,true)],[(12,false)]],reordered)

def blockedState : State := (openState.1 ++ [[(14,true)]],reordered)

theorem sameRaw : blockedState.2 = openState.2 := rfl

theorem old_tail_misses : AdjacentCycle.trimTail openState = openState := by decide +kernel

private theorem keys_include_ends :
    label 0 ∈ Projected.keys openState ∧ label 1 ∈ Projected.keys openState := by decide +kernel

private theorem board_private : ∀ x ∈ openState.1.vars,x ∉ cycleInterior label := by decide +kernel

private theorem every_row_is_internal : ∀ t ∈ reordered, Ports.touches (cycleInterior label) t = true := by
  decide +kernel

theorem relabeled_empties : (RegionPeel.core 5 openState).2 = [] := by
  have injective : Function.Injective label := by intro x y h; unfold label at h; omega
  have shape : Ports.body openState.2 (cycleInterior label) ⊆ Pivot.cycle.map (Pivot.rename label) := by
    intro r used
    obtain ⟨t,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact List.mem_map_of_mem (List.mem_reverse.mp hr)
  have no := renamed_cycle_erased openState injective keys_include_ends.1 keys_include_ends.2 board_private shape
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have present : r ∈ reordered := (RegionPeel.core_rows 5 openState).subset used
  have live : r ∈ Ports.body (RegionPeel.core 5 openState).2 (cycleInterior label) :=
    List.mem_filter.mpr ⟨used,every_row_is_internal r present⟩
  rw [no] at live
  exact List.not_mem_nil live

theorem extra_unit_unsat : ¬ Sat blockedState := by
  rintro ⟨a,base,body⟩
  change CNF.eval a ([[(10,true)],[(12,false)],[(14,true)]] : CNF Nat) = true at base
  simp only [CNF.eval_cons,CNF.eval_nil,Cslib.Logic.PL.Clause.eval_cons,
    Cslib.Logic.PL.Clause.eval_nil,Literal.eval,Bool.or_false,Bool.and_true,Bool.and_eq_true,
    beq_iff_eq] at base
  have there : ((12,10,14) : Triple) ∈ reordered := by decide +kernel
  have row := body (12,10,14) there
  change a 12 = a 10 ∨ a 12 = a 14 at row
  simp [base.1,base.2.1,base.2.2] at row

theorem extra_unit_prevents_empty : (RegionPeel.core 5 blockedState).2 ≠ [] := by
  intro empty
  apply extra_unit_unsat
  apply (RegionPeel.core_sat 5 blockedState).mp
  refine ⟨fun x => x != 12,?_,?_⟩
  · rw [RegionPeel.core_frame]
    rfl
  · rw [empty]
    simp [Source]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel.Examples
