import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredPatch
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def centeredKeys (r n : Nat) : List Nat := (List.range n).map (centeredThreshold r)

theorem centered_keys_nodup {r : Nat} (positive : 0<r) (n : Nat) :
    (centeredKeys r n).Nodup := by
  unfold centeredKeys
  apply List.Nodup.map _ (List.nodup_range)
  intro a b eq
  unfold centeredThreshold at eq
  have e := Nat.eq_of_mul_eq_mul_left positive eq
  omega

theorem centered_ramps_keys (r n : Nat) :
    centeredRamps r n = (centeredKeys r n).map (fun t => (t,1)) := by
  simp [centeredRamps,centeredKeys,List.map_map,Function.comp_def]

theorem unit_bucket (ts : List Nat) (unique : ts.Nodup) (k : Nat) :
    bucketMass (ts.map fun t => (t,1)) k=if k ∈ ts then 1 else 0 := by
  induction ts with
  | nil => simp [bucketMass]
  | cons t ts ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp unique
    simp only [bucketMass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih rest]
    by_cases eq : t=k
    · subst t
      simp [outside]
    · simp [eq,Ne.symm eq]

theorem centered_bucket {r : Nat} (positive : 0<r) (n k : Nat) :
    bucketMass (centeredRamps r n) k=if k ∈ centeredKeys r n then 1 else 0 := by
  rw [centered_ramps_keys,unit_bucket _ (centered_keys_nodup positive n)]

theorem prefix_zero_bucket (rs : Ramps) : prefixMass rs 0=bucketMass rs 0 := by
  simp [prefixMass,bucketMass]

theorem profile_from_buckets (rs ts : Ramps) (K L : Nat)
    (buckets : ∀ k<L, bucketMass rs k=K*bucketMass ts k) :
    ∀ k≤L, profile rs k=(K:Int)*profile ts k := by
  have pref (k : Nat) (hk : k<L) : prefixMass rs k=K*prefixMass ts k := by
    induction k with
    | zero => simpa only [prefix_zero_bucket] using buckets 0 hk
    | succ k ih =>
      rw [prefix_step,prefix_step,ih (by omega),buckets _ hk,Nat.mul_add]
  intro k hk
  induction k with
  | zero => simp [profile_zero]
  | succ k ih =>
    have a := profile_difference rs k
    have b := profile_difference ts k
    rw [pref k (by omega),ih (by omega)] at a
    push_cast at a
    linear_combination a-(K:Int)*b

def centeredGridLimit (r n : Nat) : Nat := r*(2*n+1)

def centeredProfileCheck (rs : Ramps) (r n : Nat) : Bool :=
  let K := bucketMass rs r
  let keys := centeredKeys r (min n rs.length)
  let L := centeredGridLimit r n
  decide (0<r) && decide (n≤rs.length) && (K != 0) &&
    keys.all (fun t => bucketMass rs t == K) &&
    rs.all (fun p => (p.2 == 0) || decide (L≤p.1) || keys.contains p.1)

theorem centered_profile_check_sound {rs : Ramps} {r n : Nat}
    (passed : centeredProfileCheck rs r n=true) : CenteredFit rs r n (bucketMass rs r) := by
  let K := bucketMass rs r
  let L := centeredGridLimit r n
  change (decide (0<r) && decide (n≤rs.length) && (K != 0) &&
    (centeredKeys r (min n rs.length)).all (fun t => bucketMass rs t == K) &&
    rs.all (fun p => (p.2 == 0) || decide (L≤p.1) ||
      (centeredKeys r (min n rs.length)).contains p.1))=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,beq_iff_eq,
    Bool.or_eq_true,List.contains_iff_mem] at passed
  have positive := passed.1.1.1.1
  have cap := passed.1.1.1.2
  rw [min_eq_left cap] at passed
  have buckets (k : Nat) (hk : k<L) : bucketMass rs k=K*bucketMass (centeredRamps r n) k := by
    rw [centered_bucket positive]
    by_cases inside : k ∈ centeredKeys r n
    · simp [inside,passed.1.2 k inside]
    · simp only [inside,ite_false,mul_zero]
      by_contra nz
      obtain ⟨p,mem,eq,pos⟩ := (bucket_positive rs k).mp (Nat.pos_of_ne_zero nz)
      have cover := passed.2 p mem
      rw [eq] at cover
      rcases cover with (zero | away) | present
      · omega
      · omega
      · exact inside present
  have prof := profile_from_buckets rs (centeredRamps r n) K L buckets
  intro q s cq cs
  have radius : (2*(r:Int)*q+s).natAbs≤L := by
    have tri := Int.natAbs_add_le (2*(r:Int)*q) s
    rw [Int.natAbs_mul,Int.natAbs_mul] at tri
    simp only [show (2:Int).natAbs=2 by decide,Int.natAbs_natCast] at tri
    unfold L centeredGridLimit
    nlinarith only [tri,Nat.mul_le_mul_left (2*r) cq,cs]
  change profile rs (2*(r:Int)*q+s).natAbs=_
  rw [prof _ radius]
  change (K:Int)*signedProfile (centeredRamps r n) (2*(r:Int)*q+s)=_
  rw [grid_centered_fit r n positive q s cq cs]
  push_cast
  ring

#print axioms profile_from_buckets
#print axioms centered_profile_check_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

