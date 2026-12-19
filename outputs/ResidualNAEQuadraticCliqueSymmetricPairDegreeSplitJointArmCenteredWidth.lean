import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredPatch
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDyadicWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem dyadic_values_length (n : Nat) : (dyadicValues n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dyadicValues,ih]

theorem dyadic_radius (n : Nat) : fieldLimit (dyadicValues n)=2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (2^n:Nat)+fieldLimit (dyadicValues n)=2^(n+1)-1
    rw [ih,pow_succ]
    have pos : 0 < (2:Nat)^n := pow_pos (by decide) _
    omega

def shiftedDyadicRows (n : Nat) : GridRows :=
  (dyadicValues n).zipIdx.map (fun (w,i) => (i,1,w))

theorem shifted_row_bounds (n : Nat) :
    baseRadius (gridCoarse (shiftedDyadicRows n))=n ∧
      baseRadius (gridFine (shiftedDyadicRows n))=2^n-1 := by
  have coarse : (gridCoarse (shiftedDyadicRows n)).map (fun d => d.2.natAbs)=
      (dyadicValues n).map (fun _ => (1:Nat)) := by
    simp only [gridCoarse,shiftedDyadicRows,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (dyadicValues n),List.map_map]
    rfl
  have fine : (gridFine (shiftedDyadicRows n)).map (fun d => d.2.natAbs)=
      (dyadicValues n).map Int.natAbs := by
    simp only [gridFine,shiftedDyadicRows,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (dyadicValues n),List.map_map]
    rfl
  constructor
  · unfold baseRadius
    rw [coarse]
    simp [dyadic_values_length]
  · unfold baseRadius
    rw [fine]
    exact dyadic_radius n

theorem shifted_interval (r n k : Nat) (hk : k<2^n) :
    ∃ c : Nat, ((2*r*c+k:Nat):Int) ∈ fieldValues ((dyadicValues n).map fun w => 2*(r:Int)+w) := by
  induction n generalizing k with
  | zero =>
    have z : k=0 := by simp at hk; omega
    exact ⟨0,by simp [dyadicValues,fieldValues,z]⟩
  | succ n ih =>
    by_cases small : k<2^n
    · obtain ⟨c,hc⟩ := ih k small
      exact ⟨c,from_tail_values (2*(r:Int)+(2^n:Nat)) _ hc⟩
    · have rest : k-2^n<2^n := by rw [pow_succ] at hk; omega
      obtain ⟨c,hc⟩ := ih (k-2^n) rest
      refine ⟨c+1,?_⟩
      have h := head_plus_tail_value (2*(r:Int)+(2^n:Nat)) _ hc
      change (2*(r:Int)+(2^n:Nat))+((2*r*c+(k-2^n):Nat):Int) ∈
        fieldValues ((dyadicValues (n+1)).map fun w => 2*(r:Int)+w) at h
      convert h using 1
      push_cast
      rw [Nat.cast_sub (by omega : 2^n≤k)]
      push_cast
      ring

theorem shifted_dyadic_width (r n : Nat) (large : 2^n≤r) :
    2^n≤(fieldValues ((dyadicValues n).map fun w => 2*(r:Int)+w)).length := by
  let vs := fieldValues ((dyadicValues n).map fun w => 2*(r:Int)+w)
  let residues := vs.toFinset.image (fun h => h.natAbs%(2*r))
  have sub : Finset.range (2^n) ⊆ residues := by
    intro k hk
    have lt := Finset.mem_range.mp hk
    obtain ⟨c,hc⟩ := shifted_interval r n k lt
    refine Finset.mem_image.mpr ⟨((2*r*c+k:Nat):Int),List.mem_toFinset.mpr hc,?_⟩
    rw [Int.natAbs_natCast,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have count := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_range,List.toFinset_card_of_nodup (values_nodup _)] at count

theorem shifted_family_width (n : Nat) :
    2^n≤(fieldValues ((gridJoined (2^n) (shiftedDyadicRows n)).map Prod.snd)).length := by
  have eq : (gridJoined (2^n) (shiftedDyadicRows n)).map Prod.snd=
      (dyadicValues n).map fun w => 2*((2^n:Nat):Int)+w := by
    simp only [gridJoined,joinGridRow,shiftedDyadicRows,List.map_map,Function.comp_def,mul_one]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (dyadicValues n),List.map_map]
    rfl
  rw [eq]
  exact shifted_dyadic_width (2^n) n le_rfl

theorem shifted_family_fits (n : Nat) :
    SampleFits (centeredRamps (2^n) n) (gridJoined (2^n) (shiftedDyadicRows n)) := by
  have b := shifted_row_bounds n
  exact centered_grid_sample_fit (grid_centered_fit (2^n) n (pow_pos (by decide) _)) _
    (Nat.le_of_eq b.1) (b.2.le.trans (Nat.sub_le _ _))

theorem shifted_family_labels (n : Nat) :
    ((gridJoined (2^n) (shiftedDyadicRows n)).map Prod.fst).Nodup := by
  simpa only [gridJoined,joinGridRow,shiftedDyadicRows,List.map_map,Function.comp_def]
    using List.nodup_zipIdx_map_snd (dyadicValues n)

theorem dyadic_values_nonnegative (n : Nat) {w : Int} (mem : w ∈ dyadicValues n) : 0≤w := by
  induction n with
  | zero => simp [dyadicValues] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with eq | hm
    · rw [eq]
      positivity
    · exact ih hm

theorem shifted_singletons_nonzero (n : Nat) (pos : 0<n) :
    ∀ d ∈ gridJoined (2^n) (shiftedDyadicRows n), signedProfile (centeredRamps (2^n) n) d.2<0 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  obtain ⟨pair,hpair,rfl⟩ := List.mem_map.mp he
  have mem : pair.1 ∈ dyadicValues n := by
    have hm := List.mem_map_of_mem hpair (f:=Prod.fst)
    rwa [List.zipIdx_map_fst] at hm
  have nz := dyadic_values_nonnegative n mem
  have sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem :
    pair.1.natAbs ∈ (dyadicValues n).map Int.natAbs)
  change pair.1.natAbs≤fieldLimit (dyadicValues n) at sum
  rw [dyadic_radius] at sum
  have lowhigh : -((2^n:Nat):Int)≤pair.1 ∧ pair.1≤((2^n:Nat):Int) := by
    rw [← abs_le,← Int.natCast_natAbs]
    exact_mod_cast (sum.trans (Nat.sub_le _ _))
  have exact := centered_profile_exact (2^n) n 1 pair.1 (pow_pos (by decide) _) (by simpa using Nat.succ_le_of_lt pos)
    lowhigh.1 lowhigh.2
  change signedProfile (centeredRamps (2^n) n) (2*((2^n:Nat):Int)*1+pair.1)<0
  rw [exact]
  have positive : 0<((2^n:Nat):Int) := by exact_mod_cast (pow_pos (by decide : 0<(2:Nat)) n)
  simp only [one_pow,mul_one,one_mul]
  linarith only [positive,nz]

theorem shifted_family_zero_slope (n : Nat) : slope (centeredRamps (2^n) n)=0 := by
  unfold slope prefixMass centeredRamps
  rw [List.map_map]
  have all : (List.range n).map ((fun r : Ramp => if r.1≤(0:Nat) then r.2 else 0) ∘
      fun j => (centeredThreshold (2^n) j,1))=(List.range n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j _
    have pos : 0<centeredThreshold (2^n) j := by
      unfold centeredThreshold
      positivity
    simp [Nat.ne_of_gt pos]
  rw [all]
  simp

#print axioms shifted_family_width
#print axioms shifted_family_fits
#print axioms shifted_family_labels
#print axioms shifted_singletons_nonzero
#print axioms shifted_family_zero_slope

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

