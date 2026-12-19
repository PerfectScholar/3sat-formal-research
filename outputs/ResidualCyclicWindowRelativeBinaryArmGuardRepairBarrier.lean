import ResidualCyclicWindowRelativeBinaryArmGuardRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.Barrier

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1700000

def allOnParity (k : Nat) : Bool := ((targetNames k).map fun _ => true).sum

def oppositeParity (k : Nat) : Rows :=
  ⟨targetNames k,!(allOnParity k)⟩ :: (List.range k).map (fun i => pin i true)

private theorem targets_nodup (k : Nat) : (targetNames k).Nodup := by
  unfold targetNames
  exact List.nodup_range.map (fun i j eq => by omega)

theorem full_demand_impossible (k : Nat) : ¬ Satisfiable (oppositeParity k,board k) := by
  rintro ⟨a,rows,ordinary⟩
  have forced (i : Nat) (hi : i < k) : a i = true :=
    (pin_exact a i true).mp (rows _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.mpr hi))))
  have full (v : Nat) (seen : v ∈ targetNames k) : a v = true := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
    have active := forced i (List.mem_range.mp hi)
    exact (board_exact k a).mp ordinary i (List.mem_range.mp hi) active
  have main := rows ⟨targetNames k,!(allOnParity k)⟩ List.mem_cons_self
  change ((targetNames k).map a).sum = !(allOnParity k) at main
  rw [List.map_congr_left full] at main
  change allOnParity k = !(allOnParity k) at main
  cases h : allOnParity k <;> simp [h] at main

theorem proper_demand_extends {k : Nat} {wanted : List Nat}
    (misses : ∃ v ∈ targetNames k,v ∉ wanted) :
    ∃ a,(oppositeParity k).Holds a ∧ ∀ v ∈ wanted,a v = true := by
  obtain ⟨v,inFrame,untouched⟩ := misses
  let a (x : Nat) : Bool := decide (x ≠ v)
  have toggle (x : Nat) : a x = (true : Bool) + decide (x = v) := by
    by_cases hx : x = v <;> simp [a,hx] <;> decide
  have single : ((targetNames k).map fun w => decide (w = v)).sum = true := by
    change XORSAT.coefficient (targetNames k) v = true
    rw [AffineRows.coefficient_mem _ (targets_nodup k)]
    exact List.contains_iff_mem.mpr inFrame
  refine ⟨a,?_,fun x hit => by
    have diff : x ≠ v := fun eq => untouched (eq ▸ hit)
    simp [a,diff]⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | later
  · change ((targetNames k).map a).sum = !allOnParity k
    have eqFun : a = fun x => (true : Bool) + decide (x = v) := funext toggle
    rw [eqFun,List.sum_map_add,single]
    change allOnParity k + true = !allOnParity k
    cases allOnParity k <;> rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp later
    have low := List.mem_range.mp hi
    have high := ((targetNames_exact k v).mp inFrame).1
    have different : i ≠ v := by omega
    exact (pin_exact a i true).mpr (by simp [a,different])

/-- No fixed number of active-arm probes can suffice on all affine widths. -/
theorem shorter_demand_extends {k : Nat} (wanted : List Nat) (short : wanted.length < k) :
    ∃ a,(oppositeParity k).Holds a ∧ ∀ v ∈ wanted,a v = true := by
  apply proper_demand_extends
  by_contra no
  have total : targetNames k ⊆ wanted := fun v hv => Classical.byContradiction fun notHit => no ⟨v,hv,notHit⟩
  have size := (targets_nodup k).length_le_of_subset total
  have length : (targetNames k).length = k := by simp [targetNames]
  omega

#print axioms full_demand_impossible
#print axioms proper_demand_extends
#print axioms shorter_demand_extends

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.Barrier
