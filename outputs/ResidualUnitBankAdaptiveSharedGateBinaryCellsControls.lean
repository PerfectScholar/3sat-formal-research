import ResidualUnitBankAdaptiveSharedGateBinaryCellsSweep

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells.Controls

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Bits Pins Query regions valueAt)
open TwoTerminal (bits_complete specification)
open SharedDenials (prepareEntry read)

set_option maxHeartbeats 420000
set_option maxRecDepth 1800

def positive : CNF Nat :=
  [[(1,true)],[(0,true),(2,false),(3,false)],[(0,true),(2,false),(3,true)],[(0,true),(2,true),(3,false)]]

abbrev positiveQuery : Query := (positive,(0,1))

private theorem positive_cut : (0,1) ∈ CrossDenials.pairs positive := by decide +kernel
private theorem positive_area : [2,3] ∈ regions positiveQuery := by decide +kernel
private theorem positive_model : positive.eval (fun v => v == 1) = true := by decide +kernel

private theorem positive_all_binary : ∀ b : Bits,
    binary (specification positive (0,1) [2,3] b.1 b.2) = true := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

theorem binary_acceptance :
    outcome (specification positive (0,1) [2,3] false true) = some true := by decide +kernel

private theorem positive_witness_missed :
    PairPart.witnesses (read (prepareEntry positiveQuery [2,3]).2.2 (false,true))
      (PairPart.sampleBank (prepareEntry positiveQuery [2,3]).2.1 (prepareEntry positiveQuery [2,3]).1) = false := by
  decide +kernel

private theorem positive_mask_allows :
    valueAt (false,true) (CrossDenials.mask ((CrossDenials.snapshot positive).1,(0,1))) ≠ some false := by
  let a : Nat → Bool := fun v => v == 1
  let q : Query := ((CrossDenials.snapshot positive).1,(0,1))
  have size : ∀ c ∈ q.1,c.length ≤ 2 := CrossDenials.background_width positive (CrossDenials.records positive)
  have works : (PairPart.emit q.2 (CrossDenials.mask q)).eval a = true :=
    (CrossDenials.mask_exact (q := q) size a).mpr
      ⟨a,CrossDenials.background_entails (fun _ h => h) positive_model,rfl,rfl⟩
  exact (PairPart.emit_eval q.2 _ a).mp works

theorem previous_leaves_positive :
    [2,3] ∉ (CrossDenials.select (CrossDenials.snapshot positive).1 (CrossDenials.record positive (0,1))).2 := by
  have stored : CrossDenials.record positive (0,1) ∈ CrossDenials.records positive :=
    List.mem_map_of_mem positive_cut
  intro selected
  have found := ((CrossDenials.selected_iff stored _ [2,3]).mp selected).2
  have answer := List.all_eq_true.mp found (false,true) (bits_complete _ _)
  change (if valueAt (false,true) (CrossDenials.mask ((CrossDenials.snapshot positive).1,(0,1))) == some false then
    true else PairPart.witnesses (read (prepareEntry positiveQuery [2,3]).2.2 (false,true))
      (PairPart.sampleBank (prepareEntry positiveQuery [2,3]).2.1 (prepareEntry positiveQuery [2,3]).1)) = true
    at answer
  simp only [beq_iff_eq,positive_mask_allows,ite_false,positive_witness_missed,Bool.false_eq_true] at answer

theorem selects_positive : [2,3] ∈ (select (snapshot positive).1 (record positive (0,1))).2 :=
  selects_binary_region positive_cut positive_area positive_all_binary

def negative : CNF Nat :=
  [[(0,true),(2,false),(3,true)],[(0,true),(2,true),(3,false)],
   [(1,true),(2,true),(3,true)],[(1,true),(2,false),(3,false)]]

abbrev negativeQuery : Query := (negative,(0,1))

private theorem negative_cut : (0,1) ∈ CrossDenials.pairs negative := by decide +kernel
private theorem negative_area : [2,3] ∈ regions negativeQuery := by decide +kernel

theorem negative_has_no_unit_refutation :
    Probe.scan 0 (specification negative (0,1) [2,3] false false) = false := by decide +kernel

theorem binary_refutation :
    outcome (specification negative (0,1) [2,3] false false) = some false := by decide +kernel

private theorem negative_pairs :
    CrossDenials.pairs negative = [(0,2),(0,3),(0,1),(2,3),(1,2),(1,3)] := by decide +kernel

private theorem old_background_empty : (CrossDenials.snapshot negative).1 = [] := by
  have h02 : CrossDenials.learned (CrossDenials.record negative (0,2)) = [] := by decide +kernel
  have h03 : CrossDenials.learned (CrossDenials.record negative (0,3)) = [] := by decide +kernel
  have h01 : CrossDenials.learned (CrossDenials.record negative (0,1)) = [] := by decide +kernel
  have h23 : CrossDenials.learned (CrossDenials.record negative (2,3)) = [] := by decide +kernel
  have h12 : CrossDenials.learned (CrossDenials.record negative (1,2)) = [] := by decide +kernel
  have h13 : CrossDenials.learned (CrossDenials.record negative (1,3)) = [] := by decide +kernel
  change (CrossDenials.smallRows negative ++
    (CrossDenials.records negative).flatMap CrossDenials.learned).dedup = []
  rw [CrossDenials.records,negative_pairs]
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,h02,h03,h01,h23,h12,h13,List.nil_append]
  decide +kernel

theorem previous_keeps_negative_cell :
    valueAt (false,false) (CrossDenials.mask ((CrossDenials.snapshot negative).1,(0,1))) = none := by
  rw [old_background_empty,CrossDenials.mask_cell]
  decide +kernel

theorem excludes_negative_cell :
    valueAt (false,false) (CrossDenials.mask ((snapshot negative).1,(0,1))) = some false := by
  have stored : record negative (0,1) ∈ records negative := List.mem_map_of_mem negative_cut
  have fused : valueAt (false,false) (record negative (0,1)).2.2 = some false :=
    (fused_cell ..).mpr ((denied_iff negativeQuery (false,false)).mpr ⟨[2,3],negative_area,binary_refutation⟩)
  exact mask_respects_learned stored (false,false) fused

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells.Controls
