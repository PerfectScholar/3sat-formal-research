import ResidualNAEQuadraticCliquePartition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand

open Cslib.Complexity
open Iteration (Feasible)

set_option maxHeartbeats 2100000

def shift (base : Nat) (ds : List Nat) : List Nat := ds.map (base + ·)

def Half (ds : List Nat) : Prop :=
  ∃ chosen : List Nat, chosen.Sublist ds ∧ 2*chosen.length = ds.length ∧ 2*chosen.sum = ds.sum

theorem shift_sum (base : Nat) (ds : List Nat) :
    (shift base ds).sum = base*ds.length + ds.sum := by
  induction ds with
  | nil => simp [shift]
  | cons d ds ih =>
    change base+d + (shift base ds).sum = base*(ds.length+1) + (d+ds.sum)
    rw [ih]
    ring

theorem shifted_partition_iff {base : Nat} {ds : List Nat} (large : ds.sum < base) :
    shift base ds ∈ Partition ↔ Half ds := by
  have read (zs : List Nat) : 2*(shift base zs).sum = base*(2*zs.length) + 2*zs.sum := by
    rw [shift_sum]
    ring
  rw [mem_Partition_iff_sublist]
  constructor
  · rintro ⟨ws,sub,eq⟩
    obtain ⟨zs,hzs,rfl⟩ := List.sublist_map_iff.mp sub
    change 2*(shift base zs).sum = (shift base ds).sum at eq
    rw [read,shift_sum] at eq
    have sumBound := List.Sublist.sum_le_sum hzs (fun z _ => Nat.zero_le z)
    have card : 2*zs.length = ds.length := by
      rcases lt_trichotomy (2*zs.length) ds.length with lt | same | gt
      · have diff := Nat.mul_le_mul_left base (Nat.succ_le_of_lt lt)
        rw [Nat.mul_succ] at diff
        omega
      · exact same
      · have diff := Nat.mul_le_mul_left base (Nat.succ_le_of_lt gt)
        rw [Nat.mul_succ] at diff
        omega
    refine ⟨zs,hzs,card,?_⟩
    rw [card] at eq
    omega
  · rintro ⟨zs,hzs,card,eq⟩
    refine ⟨shift base zs,hzs.map _,?_⟩
    rw [read,shift_sum,card,eq]

def pad (xs : List Nat) : List Nat := xs ++ List.replicate xs.length 0

@[simp] theorem pad_sum (xs : List Nat) : (pad xs).sum = xs.sum := by
  simp [pad,List.sum_replicate]

@[simp] theorem pad_length (xs : List Nat) : (pad xs).length = 2*xs.length := by
  simp [pad,two_mul]

theorem half_pad_iff (xs : List Nat) : Half (pad xs) ↔ xs ∈ Partition := by
  rw [mem_Partition_iff_sublist]
  constructor
  · rintro ⟨zs,hzs,_,eq⟩
    obtain ⟨chosen,zero,rfl,inXS,inPad⟩ := List.sublist_append_iff.mp hzs
    obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp inPad
    exact ⟨chosen,inXS,by simpa [List.sum_replicate] using eq⟩
  · rintro ⟨chosen,inXS,eq⟩
    let zeros := List.replicate (xs.length-chosen.length) 0
    have enough := inXS.length_le
    have hz : zeros.Sublist (List.replicate xs.length 0) :=
      (List.replicate_sublist_replicate 0).mpr (Nat.sub_le ..)
    refine ⟨chosen ++ zeros,inXS.append hz,?_,?_⟩
    · simp [zeros,Nat.add_sub_of_le enough]
    · simpa [zeros,List.sum_replicate] using eq

def baseOf (xs : List Nat) : Nat := xs.foldl min xs.sum

def deviations (xs : List Nat) : List Nat := xs.map (· - baseOf xs)

theorem base_le {xs : List Nat} {x : Nat} (present : x ∈ xs) : baseOf xs ≤ x := by
  have fold_le (ys : List Nat) (base : Nat) : ys.foldl min base ≤ base := by
    induction ys generalizing base with
    | nil => simp
    | cons y ys ih => exact (ih (min base y)).trans (min_le_left ..)
  have member_bound (ys : List Nat) (base : Nat) (h : x ∈ ys) : ys.foldl min base ≤ x := by
    induction ys generalizing base with
    | nil => simp at h
    | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hy
      · exact (fold_le ys _).trans (min_le_right ..)
      · exact ih _ hy
  exact member_bound xs xs.sum present

theorem shift_deviations (xs : List Nat) : shift (baseOf xs) (deviations xs) = xs := by
  simp only [shift,deviations,List.map_map,Function.comp_def]
  have same : xs.map (fun w => baseOf xs + (w-baseOf xs)) = xs.map id := by
    apply List.map_congr_left
    intro w seen
    simpa [Nat.add_comm] using Nat.sub_add_cancel (base_le seen)
  simpa using same

def paddedBase (factor : Nat) (xs : List Nat) : Nat := (factor+1)*(xs.sum+1)

def packed (factor : Nat) (xs : List Nat) : List Nat := shift (paddedBase factor xs) (pad xs)

theorem pad_dominates (factor : Nat) (xs : List Nat) : (pad xs).sum < paddedBase factor xs := by
  unfold paddedBase
  rw [pad_sum,Nat.add_mul,Nat.one_mul]
  omega

theorem pad_deviation_small (factor : Nat) {xs : List Nat} {d : Nat} (present : d ∈ pad xs) :
    factor*d < paddedBase factor xs := by
  have le : d ≤ xs.sum := by
    simpa using List.single_le_sum (fun n _ => Nat.zero_le n) d present
  apply (Nat.mul_le_mul_left factor le).trans_lt
  unfold paddedBase
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem packed_weight_bounds (factor : Nat) {xs : List Nat} {w : Nat} (present : w ∈ packed factor xs) :
    paddedBase factor xs ≤ w ∧ factor*w ≤ (factor+1)*paddedBase factor xs := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp present
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (pad_deviation_small factor hd).le _

def narrowEnergy (factor : Nat) (xs : List Nat) : Energy := partitionEnergy (packed factor xs)

theorem narrow_energy_iff (factor : Nat) (xs : List Nat) :
    Feasible (narrowEnergy factor xs) ↔ xs ∈ Partition :=
  (partition_energy_iff _).trans ((shifted_partition_iff (pad_dominates factor xs)).trans (half_pad_iff xs))

def Promised (factor : Nat) (e : Energy) : Prop :=
  ∃ base ds, e = partitionEnergy (shift base ds) ∧ ds.sum < base ∧ ∀ d ∈ ds, factor*d < base

theorem narrow_in_promise (factor : Nat) (xs : List Nat) : Promised factor (narrowEnergy factor xs) :=
  ⟨paddedBase factor xs,pad xs,rfl,pad_dominates factor xs,fun _ => pad_deviation_small factor⟩

#print axioms shifted_partition_iff
#print axioms half_pad_iff
#print axioms shift_deviations
#print axioms packed_weight_bounds
#print axioms narrow_energy_iff
#print axioms narrow_in_promise

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand
