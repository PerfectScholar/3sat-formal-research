import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepair

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity
open scoped List

set_option maxHeartbeats 1700000

abbrev Network := Demands × Wires

def loadName (i : Nat) : Nat := i+2

def hubDemand (xs : List Nat) : Demands :=
  (0,xs.sum+1)::(1,xs.sum+1)::(xs.zipIdx.map fun p => (loadName p.2,2*p.1))

def itemWires (p : Nat × Nat) : Wires :=
  [((0,loadName p.2),2*p.1),((1,loadName p.2),2*p.1)]

def hubNetwork (xs : List Nat) : Network := (hubDemand xs,xs.zipIdx.flatMap itemWires)

def chosenItems (xs : List Nat) (side : Nat → Bool) : List Nat :=
  (xs.zipIdx.filter fun p => side (loadName p.2)).map Prod.fst

private theorem selected_sum {α : Type} (xs : List α) (val : α → Nat) (keep : α → Bool) :
    ((xs.map fun p => if keep p then val p else 0)).sum = ((xs.filter keep).map val).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases h : keep p <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
      Bool.false_eq_true,ite_false,ite_true,zero_add,ih]

theorem chosen_items_sum (xs : List Nat) (side : Nat → Bool) :
    (chosenItems xs side).sum+(chosenItems xs (fun v => !side v)).sum = xs.sum := by
  unfold chosenItems
  rw [← selected_sum,← selected_sum,← List.sum_map_add]
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs]
  congr 1
  apply List.map_congr_left
  intro p _
  cases h : side (loadName p.2) <;> simp [h]

theorem chosen_items_sublist (xs : List Nat) (side : Nat → Bool) : chosenItems xs side <+ xs := by
  simpa only [chosenItems,List.zipIdx_map_fst] using
    (List.filter_sublist (p := fun p : Nat × Nat => side (loadName p.2)) (l := xs.zipIdx)).map Prod.fst

theorem every_sublist_on_opposite_hubs {xs ys : List Nat} (sub : ys <+ xs) :
    ∃ side : Nat → Bool, side 0 = true ∧ side 1 = false ∧ chosenItems xs side = ys := by
  obtain ⟨mask,_,exactMask⟩ := exists_maskSelect_eq sub
  let side (v : Nat) := if v = 0 then true else if v = 1 then false else mask.getD (v-2) false
  refine ⟨side,rfl,rfl,?_⟩
  rw [← exactMask]
  unfold chosenItems maskSelect
  rfl

theorem hub_mass (xs : List Nat) (side : Nat → Bool) :
    mass (hubDemand xs) side = (if side 0 then xs.sum+1 else 0)+(if side 1 then xs.sum+1 else 0)+
      2*(chosenItems xs side).sum := by
  simp only [mass,hubDemand,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  have line : ((xs.zipIdx.map fun p => if side (loadName p.2) then 2*p.1 else 0)).sum =
      2*(chosenItems xs side).sum := by
    rw [selected_sum,chosenItems,List.sum_map_mul_left]
  rw [line]
  omega

private theorem capacity_flat {α : Type} (xs : List α) (f : α → Wires) (side : Nat → Bool) :
    capacity (xs.flatMap f) side = ((xs.map fun x => capacity (f x) side)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih
    simp only [capacity,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at tail ⊢
    rw [tail]

theorem equal_hubs_capacity (xs : List Nat) (side : Nat → Bool) (same : side 0 = side 1) :
    capacity (hubNetwork xs).2 side = 4*(chosenItems xs (fun v => side v != side 0)).sum := by
  change capacity (xs.zipIdx.flatMap itemWires) side = _
  rw [capacity_flat,chosenItems,← List.sum_map_mul_left,← selected_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  cases a : side 0 <;> cases b : side (loadName p.2) <;> simp [itemWires,capacity,← same,a,b] <;> omega

theorem opposite_hubs_capacity (xs : List Nat) (side : Nat → Bool) (apart : side 0 ≠ side 1) :
    capacity (hubNetwork xs).2 side = 2*xs.sum := by
  change capacity (xs.zipIdx.flatMap itemWires) side = _
  rw [capacity_flat]
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  cases a : side 0 <;> cases b : side 1 <;> cases c : side (loadName p.2) <;>
    simp [a,b] at apart <;> simp [itemWires,capacity,a,b,c]

private theorem equal_hubs_no_failure (xs : List Nat) (side : Nat → Bool) (same : side 0 = side 1) :
    min (mass (hubNetwork xs).1 side) (mass (hubNetwork xs).1 (fun v => !side v)) ≤
      capacity (hubNetwork xs).2 side := by
  change min (mass (hubDemand xs) side) (mass (hubDemand xs) (fun v => !side v)) ≤ _
  rw [hub_mass,hub_mass,equal_hubs_capacity xs side same]
  cases h : side 0
  · have h₁ : side 1 = false := same.symm.trans h
    simp only [h₁,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,zero_add,Bool.bne_false]
    apply (min_le_left _ _).trans
    change 2*(chosenItems xs side).sum ≤ 4*(chosenItems xs side).sum
    omega
  · have h₁ : side 1 = true := same.symm.trans h
    simp only [h₁,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,zero_add,Bool.bne_true]
    apply (min_le_right _ _).trans
    omega

private theorem opposite_hubs_masses (xs : List Nat) (side : Nat → Bool) (apart : side 0 ≠ side 1) :
    mass (hubNetwork xs).1 side = xs.sum+1+2*(chosenItems xs side).sum ∧
    mass (hubNetwork xs).1 (fun v => !side v) = xs.sum+1+2*(chosenItems xs (fun v => !side v)).sum := by
  change mass (hubDemand xs) side = _ ∧ mass (hubDemand xs) (fun v => !side v) = _
  rw [hub_mass,hub_mass]
  cases h : side 0 <;> cases h₁ : side 1 <;> simp [h,h₁] at apart ⊢

theorem partition_iff_hub_cut_failure (xs : List Nat) :
    xs ∈ Partition ↔ ¬ CutPays (hubNetwork xs).1 (hubNetwork xs).2 := by
  rw [mem_Partition_iff_sublist,cut_counterexample_iff]
  constructor
  · rintro ⟨ys,sub,half⟩
    obtain ⟨side,a,b,selected⟩ := every_sublist_on_opposite_hubs sub
    have apart : side 0 ≠ side 1 := by simp [a,b]
    have balance := chosen_items_sum xs side
    obtain ⟨left,right⟩ := opposite_hubs_masses xs side apart
    rw [selected] at balance left
    refine ⟨side,?_,?_⟩ <;> rw [opposite_hubs_capacity xs side apart]
    · rw [left]
      omega
    · rw [right]
      omega
  · rintro ⟨side,left,right⟩
    have apart : side 0 ≠ side 1 := by
      intro same
      exact (not_lt_of_ge (equal_hubs_no_failure xs side same)) (lt_min left right)
    have count := chosen_items_sum xs side
    obtain ⟨m₀,m₁⟩ := opposite_hubs_masses xs side apart
    rw [opposite_hubs_capacity xs side apart,m₀] at left
    rw [opposite_hubs_capacity xs side apart,m₁] at right
    exact ⟨chosenItems xs side,chosen_items_sublist xs side,by omega⟩

theorem hub_network_bipartite (xs : List Nat) (w : Key × Nat) (used : w ∈ (hubNetwork xs).2) :
    (w.1.1 = 0 ∨ w.1.1 = 1) ∧ 2 ≤ w.1.2 := by
  obtain ⟨p,_,hw⟩ := List.mem_flatMap.mp used
  simp only [itemWires,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl <;> simp [loadName]

#print axioms partition_iff_hub_cut_failure
#print axioms hub_network_bipartite

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
