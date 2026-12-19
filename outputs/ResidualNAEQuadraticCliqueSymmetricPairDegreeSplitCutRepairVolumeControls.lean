import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairVolumeProfile
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairTwoPortLower

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1700000

theorem free_volume_le_row_count {q : Network} {boundary : List Nat} {limit : Nat}
    (bounded : ∀ d ∈ q.1, d.2 ≤ limit) : freeTotal q boundary ≤ q.1.length*limit := by
  have inside : ∀ d ∈ freeDemands q boundary, d.2 ≤ limit := by
    intro d hd
    exact bounded d (List.mem_of_mem_filter hd)
  have weight : ((freeDemands q boundary).map Prod.snd).sum ≤
      ((freeDemands q boundary).map fun _ => limit).sum :=
    List.sum_le_sum inside
  have size : (freeDemands q boundary).length ≤ q.1.length := List.length_filter_le ..
  simp only [freeTotal,mass,ite_true] 
  apply weight.trans
  rw [List.map_const',List.sum_replicate]
  exact Nat.mul_le_mul_right _ size

private theorem hub_free_demands (xs : List Nat) :
    freeDemands (hubNetwork xs) [0,1] = xs.zipIdx.map (fun p => (loadName p.2,2*p.1)) := by
  simp only [freeDemands,hubNetwork,hubDemand,List.filter_cons]
  have zero : (!([0,1].contains 0)) = false := rfl
  have one : (!([0,1].contains 1)) = false := rfl
  rw [zero,one]
  simp only [Bool.false_eq_true,ite_false]
  apply List.filter_eq_self.mpr
  intro d hd
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
  have lo : 2 ≤ loadName p.2 := by simp [loadName]
  simp
  omega

private theorem uniform_hub_quantum (n w : Nat) :
    FreeQuantum (hubNetwork (List.replicate n w)) [0,1] (2*w) := by
  intro d hd
  rw [hub_free_demands] at hd
  obtain ⟨item,seen,rfl⟩ := List.mem_map.mp hd
  have h := List.fst_mem_of_mem_zipIdx seen
  have same := (List.mem_replicate.mp h).2
  change 2*w ∣ 2*item.1
  rw [same]

private theorem hub_free_total (xs : List Nat) : freeTotal (hubNetwork xs) [0,1] = 2*xs.sum := by
  simp only [freeTotal,mass,hub_free_demands,List.map_map,Function.comp_def,ite_true]
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs,← List.sum_map_mul_left]

theorem repeated_binary_load_table_bound (n w : Nat) (positive : 0 < w) :
    (leastProfiles (hubNetwork (List.replicate n w)) [0,1] oppositePins (2*w)).length ≤ n+1 := by
  have bound := least_profiles_size (hubNetwork (List.replicate n w)) [0,1] oppositePins (2*w)
  rw [hub_free_total,List.sum_replicate,Nat.nsmul_eq_mul] at bound
  have gain : 0 < 2*w := by omega
  have exact : 2*(n*w) = n*(2*w) := by ring
  simpa only [exact,Nat.mul_div_cancel _ gain] using bound

theorem repeated_binary_load_table_exact (n w : Nat) :
    (leastProfiles (hubNetwork (List.replicate n w)) [0,1] oppositePins (2*w)).length = n+1 ∨ w = 0 := by
  by_cases zero : w = 0
  · exact .inr zero
  · left
    have positive := Nat.pos_of_ne_zero zero
    let xs := List.replicate n w
    let distinct := (List.range (n+1)).map (fun j => hubMargin xs (j*w))
    have nd : distinct.Nodup := by
      apply List.nodup_range.map
      intro i j same
      have first := congrArg Prod.fst same
      change 1-(xs.sum : Int)+2*(i*w : Nat) = 1-(xs.sum : Int)+2*(j*w : Nat) at first
      have mult : i*w = j*w := by exact_mod_cast (show ((i*w : Nat) : Int) = (j*w : Nat) by omega)
      exact Nat.eq_of_mul_eq_mul_right positive mult
    have covers : distinct ⊆ leastProfiles (hubNetwork xs) [0,1] oppositePins (2*w) := by
      intro out ho
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ho
      have le : j ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hj)
      have fit : hubMargin xs (j*w) ∈ Profiles (hubNetwork xs) [0,1] oppositePins :=
        (opposite_hub_profiles xs _).mpr ⟨List.replicate j w,List.replicate_sublist_replicate _ |>.mpr le,
          by rw [List.sum_replicate,Nat.nsmul_eq_mul]⟩
      obtain ⟨r,hr,win⟩ := least_profiles_cover (uniform_hub_quantum n w) fit
      have same := distinct_hub_profiles_incomparable (least_profiles_sound hr) fit win
      exact same ▸ hr
    have lo := nd.length_le_of_subset covers
    exact Nat.le_antisymm (repeated_binary_load_table_bound n w positive) (by simpa [distinct] using lo)

#print axioms free_volume_le_row_count
#print axioms repeated_binary_load_table_bound
#print axioms repeated_binary_load_table_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
