import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadPointDefect

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def tagOnes : Nat → Nat
  | 0 => 0
  | n+1 => 1+5*tagOnes n

def subsetTagRows (M : Nat) : List Nat → Nat → Charges
  | [], _ => []
  | a::xs, i =>
    (2*i,((M*5^i+a:Nat):Int))::(2*i+1,((M*5^i:Nat):Int))::subsetTagRows M xs (i+1)

def tagRead : List Nat → Nat → (Nat→Int) → Int
  | [],_,_ => 0
  | _::xs,i,s => s (2*i)+s (2*i+1)+5*tagRead xs (i+1) s

def tagData : List Nat → Nat → (Nat→Int) → Int
  | [],_,_ => 0
  | a::xs,i,s => (a:Int)*s (2*i)+tagData xs (i+1) s

def subsetValue : List Nat → Nat → (Nat→Bool) → Nat
  | [],_,_ => 0
  | a::xs,i,f => (if f i then a else 0)+subsetValue xs (i+1) f

def SubsetTarget (xs : List Nat) (T : Nat) : Prop :=
  ∃ f : Nat→Bool, subsetValue xs 0 f=T

def tagTarget (xs : List Nat) (T : Nat) : Nat :=
  (xs.sum+T+1)*tagOnes xs.length+T

theorem subset_tag_field (M : Nat) (xs : List Nat) (i : Nat) (s : Nat→Int) :
    fieldRows (subsetTagRows M xs i) s=
      (M:Int)*5^i*tagRead xs i s+tagData xs i s := by
  induction xs generalizing i with
  | nil => simp [subsetTagRows,fieldRows,tagRead,tagData]
  | cons a xs ih =>
    change ((M*5^i+a:Nat):Int)*s (2*i)+
      (((M*5^i:Nat):Int)*s (2*i+1)+fieldRows (subsetTagRows M xs (i+1)) s)=_
    rw [ih]
    simp only [tagRead,tagData,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

theorem ternary_bounds {s : Nat→Int} (valid : Ternary s) (i : Nat) :
    -1 ≤ s i ∧ s i ≤ 1 := by
  rcases valid i with h | h | h <;> omega

theorem tag_data_bounds (xs : List Nat) (i : Nat) {s : Nat→Int} (valid : Ternary s) :
    -(xs.sum:Int)≤tagData xs i s ∧ tagData xs i s≤(xs.sum:Int) := by
  induction xs generalizing i with
  | nil => simp [tagData]
  | cons a xs ih =>
    have h := ih (i+1)
    have spin := ternary_bounds valid (2*i)
    have az : 0≤(a:Int) := by omega
    have lower := mul_le_mul_of_nonneg_left spin.1 az
    have upper := mul_le_mul_of_nonneg_left spin.2 az
    simp only [List.sum_cons,Nat.cast_add,tagData]
    constructor <;> linarith only [h.1,h.2,lower,upper]

theorem tag_read_step (a : Nat) (xs : List Nat) (i : Nat) {s : Nat→Int}
    (valid : Ternary s) (eq : tagRead (a::xs) i s=(tagOnes (a::xs).length:Int)) :
    s (2*i)+s (2*i+1)=1 ∧ tagRead xs (i+1) s=(tagOnes xs.length:Int) := by
  have l := ternary_bounds valid (2*i)
  have r := ternary_bounds valid (2*i+1)
  simp only [tagRead,List.length_cons,tagOnes,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at eq
  omega

theorem tag_data_from_ones (xs : List Nat) (i : Nat) {s : Nat→Int}
    (valid : Ternary s) (eq : tagRead xs i s=(tagOnes xs.length:Int)) :
    tagData xs i s=(subsetValue xs i (fun j => decide (s (2*j)=1)):Int) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨pair,tail⟩ := tag_read_step a xs i valid eq
    have small : s (2*i)=0 ∨ s (2*i)=1 := by
      have other := ternary_bounds valid (2*i+1)
      have self := ternary_bounds valid (2*i)
      omega
    simp only [tagData,subsetValue,Nat.cast_add]
    rw [ih (i+1) tail]
    rcases small with h | h <;> simp [h]

def tagSpin (f : Nat→Bool) (j : Nat) : Int :=
  if j%2=0 then (if f (j/2) then 1 else 0) else (if f (j/2) then 0 else 1)

theorem tag_spin_ternary (f : Nat→Bool) : Ternary (tagSpin f) := by
  intro j
  unfold tagSpin
  split <;> split <;> simp

theorem tag_spin_even (f : Nat→Bool) (i : Nat) :
    tagSpin f (2*i)=(if f i then 1 else 0) := by
  have d : (2*i)/2=i := by omega
  have m : (2*i)%2=0 := by omega
  simp [tagSpin,d,m]

theorem tag_spin_odd (f : Nat→Bool) (i : Nat) :
    tagSpin f (2*i+1)=(if f i then 0 else 1) := by
  have d : (2*i+1)/2=i := by omega
  have m : (2*i+1)%2=1 := by omega
  simp [tagSpin,d,m]

theorem tag_spin_values (xs : List Nat) (i : Nat) (f : Nat→Bool) :
    tagRead xs i (tagSpin f)=(tagOnes xs.length:Int) ∧
    tagData xs i (tagSpin f)=(subsetValue xs i f:Int) := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    have tail := ih (i+1)
    constructor
    · simp only [tagRead,tag_spin_even,tag_spin_odd,List.length_cons,tagOnes,
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,tail.1]
      cases f i <;> simp
    · simp only [tagData,tag_spin_even,subsetValue,tail.2,Nat.cast_add]
      cases f i <;> simp

theorem tag_target_iff (xs : List Nat) (T : Nat) :
    (∃ s : Nat→Int, Ternary s ∧
      fieldRows (subsetTagRows (xs.sum+T+1) xs 0) s=(tagTarget xs T:Int)) ↔ SubsetTarget xs T := by
  let M := xs.sum+T+1
  constructor
  · rintro ⟨s,valid,field⟩
    have eq := subset_tag_field M xs 0 s
    change fieldRows (subsetTagRows M xs 0) s=((M*tagOnes xs.length+T:Nat):Int) at field
    rw [field] at eq
    push_cast at eq
    simp only [mul_one] at eq
    have data := tag_data_bounds xs 0 valid
    have pos : 0<(M:Int) := by unfold M; omega
    have lower : -(M:Int)<(T:Int)-tagData xs 0 s := by unfold M; omega
    have upper : (T:Int)-tagData xs 0 s<(M:Int) := by unfold M; omega
    have diff : (M:Int)*(tagRead xs 0 s-(tagOnes xs.length:Int))=(T:Int)-tagData xs 0 s := by
      linear_combination -eq
    have tags : tagRead xs 0 s=(tagOnes xs.length:Int) := by
      by_contra ne
      by_cases order : (tagOnes xs.length:Int)<tagRead xs 0 s
      · have h := mul_le_mul_of_nonneg_left (show (1:Int)≤tagRead xs 0 s-(tagOnes xs.length:Int) by omega) (le_of_lt pos)
        nlinarith only [h,diff,upper]
      · have h := mul_le_mul_of_nonneg_left (show tagRead xs 0 s-(tagOnes xs.length:Int)≤(-1:Int) by omega) (le_of_lt pos)
        nlinarith only [h,diff,lower]
    rw [tags,sub_self,mul_zero] at diff
    have converted := tag_data_from_ones xs 0 valid tags
    refine ⟨fun i => decide (s (2*i)=1),?_⟩
    omega
  · rintro ⟨f,hit⟩
    refine ⟨tagSpin f,tag_spin_ternary f,?_⟩
    have tags := tag_spin_values xs 0 f
    change fieldRows (subsetTagRows M xs 0) (tagSpin f)=((M*tagOnes xs.length+T:Nat):Int)
    rw [subset_tag_field,tags.1,tags.2,hit]
    push_cast
    ring

theorem tag_ones_pow_le (n i : Nat) (hi : i<n) : 5^i≤tagOnes n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [tagOnes]
    | succ i =>
      rw [tagOnes,pow_succ]
      have old := ih i (by omega)
      omega

theorem tag_ones_pow_strict (n i : Nat) (size : 2≤n) (hi : i<n) : 5^i<tagOnes n := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero =>
      have h := tag_ones_pow_le n 0 (by omega)
      simp only [pow_zero] at h ⊢
      rw [tagOnes]
      omega
    | succ i =>
      rw [tagOnes,pow_succ]
      have h := tag_ones_pow_le n i (by omega)
      omega

theorem subset_tag_row_bound (M : Nat) (xs : List Nat) (i : Nat) {e : Nat×Int}
    (mem : e ∈ subsetTagRows M xs i) :
    ∃ j : Nat, i ≤ j ∧ j < i+xs.length ∧ 0 ≤ e.2 ∧ e.2 ≤ ((M*5^j+xs.sum:Nat):Int) := by
  induction xs generalizing i e with
  | nil => simp [subsetTagRows] at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · refine ⟨i,le_rfl,by simp,by positivity,?_⟩
      change ((M*5^i+a:Nat):Int)≤((M*5^i+(a::xs).sum:Nat):Int)
      exact_mod_cast (show M*5^i+a≤M*5^i+(a::xs).sum by simp)
    rcases List.mem_cons.mp tail with rfl | rest
    · refine ⟨i,le_rfl,by simp,by positivity,?_⟩
      change ((M*5^i:Nat):Int)≤((M*5^i+(a::xs).sum:Nat):Int)
      exact_mod_cast (Nat.le_add_right (M*5^i) (a::xs).sum)
    obtain ⟨j,lo,hi,pos,bound⟩ := ih (i+1) rest
    refine ⟨j,by omega,by simp; omega,pos,?_⟩
    have le : M*5^j+xs.sum≤M*5^j+(a::xs).sum := by simp
    exact bound.trans (by exact_mod_cast le)

theorem subset_tag_avoids_target (xs : List Nat) (T : Nat) (size : 2≤xs.length)
    {e : Nat×Int} (mem : e ∈ subsetTagRows (xs.sum+T+1) xs 0) :
    e.2≠(tagTarget xs T:Int) := by
  let M := xs.sum+T+1
  obtain ⟨j,_,lt,_,bound⟩ := subset_tag_row_bound M xs 0 mem
  have greater := tag_ones_pow_strict xs.length j size (by omega)
  have scaled := Nat.mul_le_mul_left M (show 5^j+1≤tagOnes xs.length by omega)
  rw [Nat.mul_add,mul_one] at scaled
  unfold tagTarget
  change e.2≠((M*tagOnes xs.length+T:Nat):Int)
  have big : M*5^j+xs.sum<M*tagOnes xs.length+T := by unfold M at *; omega
  omega

theorem tag_target_positive (xs : List Nat) (T : Nat) (size : 2≤xs.length) : 0<tagTarget xs T := by
  have h := tag_ones_pow_le xs.length 0 (by omega)
  unfold tagTarget
  positivity

theorem subset_tag_rows_zip (M : Nat) (xs : List Nat) (i : Nat) :
    subsetTagRows M xs i=(xs.zipIdx i).flatMap (fun p =>
      [(2*p.2,((M*5^p.2+p.1:Nat):Int)),(2*p.2+1,((M*5^p.2:Nat):Int))]) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [subsetTagRows,List.zipIdx_cons,ih]

theorem tag_ones_succ_right (n : Nat) : tagOnes (n+1)=tagOnes n+5^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+5*tagOnes (n+1)=1+5*tagOnes n+5^(n+1)
    rw [ih,pow_succ]
    omega

theorem tag_ones_range (n : Nat) : tagOnes n=((List.range n).map fun j => (5:Nat)^j).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tag_ones_succ_right,ih,List.range_succ,List.map_append,List.sum_append]; simp

theorem subset_tag_names (M : Nat) (xs : List Nat) (i : Nat) :
    (subsetTagRows M xs i).map Prod.fst=List.range' (2*i) (2*xs.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    change 2*i::(2*i+1)::(subsetTagRows M xs (i+1)).map Prod.fst=
      List.range' (2*i) (2*(xs.length+1))
    rw [ih,show 2*(xs.length+1)=2*xs.length+2 by omega,List.range'_succ,List.range'_succ]
    congr 2

theorem subset_tag_labels_nodup (M : Nat) (xs : List Nat) (i : Nat) :
    ((subsetTagRows M xs i).map Prod.fst).Nodup := by
  rw [subset_tag_names]
  exact List.nodup_range' _

def subsetDefectRows (xs : List Nat) (T : Nat) : Charges :=
  subsetTagRows (xs.sum+T+1) xs 0

def subsetDefectRadius (xs : List Nat) (T : Nat) : Nat :=
  baseRadius (subsetDefectRows xs T)+tagTarget xs T

theorem subset_defect_head_fit_iff (xs : List Nat) (T : Nat) (size : 2≤xs.length) :
    HeadFits (pointDefectRamps (subsetDefectRadius xs T) (tagTarget xs T))
      (2*xs.length,(defectHead (subsetDefectRadius xs T):Int)) (subsetDefectRows xs T) ↔
      ¬SubsetTarget xs T := by
  have eq := point_defect_head_fit_iff (subsetDefectRadius xs T) (tagTarget xs T)
    (tag_target_positive xs T size) (by unfold subsetDefectRadius; omega)
    (subsetDefectRows xs T) (by unfold subsetDefectRadius; omega)
    (fun e he => subset_tag_avoids_target xs T size he) (2*xs.length)
  rw [eq]
  exact not_congr (tag_target_iff xs T)

#print axioms tag_target_iff
#print axioms subset_tag_avoids_target
#print axioms subset_defect_head_fit_iff
#print axioms subset_tag_labels_nodup

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

