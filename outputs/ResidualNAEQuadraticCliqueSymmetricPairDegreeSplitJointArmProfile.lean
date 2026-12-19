import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmObjective

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open scoped BigOperators

set_option maxHeartbeats 3500000

abbrev Ramp := Nat × Nat
abbrev Ramps := List Ramp
abbrev ProfileRequest := Ramps × Nat

def rampValue (t k : Nat) : Int := min 0 ((t:Int)-(k:Int))

def profile (rs : Ramps) (k : Nat) : Int :=
  (rs.map fun r => (r.2:Int)*rampValue r.1 k).sum

def prefixMass (rs : Ramps) (k : Nat) : Nat :=
  (rs.map fun r => if r.1 ≤ k then r.2 else 0).sum

def bucketMass (rs : Ramps) (k : Nat) : Nat :=
  (rs.map fun r => if r.1 = k then r.2 else 0).sum

def slope (rs : Ramps) : Nat := prefixMass rs 0

theorem profile_zero (rs : Ramps) : profile rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [profile,rampValue] at ih ⊢

theorem ramp_difference (t k : Nat) :
    rampValue t (k+1)-rampValue t k = if t ≤ k then -1 else 0 := by
  unfold rampValue
  by_cases h : t ≤ k <;> simp only [h,ite_true,ite_false] <;> omega

theorem profile_difference (rs : Ramps) (k : Nat) :
    profile rs (k+1)-profile rs k = -(prefixMass rs k:Int) := by
  induction rs with
  | nil => simp [profile,prefixMass]
  | cons r rs ih =>
    have d := ramp_difference r.1 k
    simp only [profile,prefixMass,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    by_cases h : r.1 ≤ k
    · rw [ite_eq_left h] at d ⊢
      linarith only [ih,show (r.2:Int)*(rampValue r.1 (k+1)-rampValue r.1 k) = -(r.2:Int) by rw [d]; ring]
    · rw [ite_eq_right h] at d ⊢
      simp only [Nat.cast_zero,zero_add]
      linarith only [ih,show (r.2:Int)*(rampValue r.1 (k+1)-rampValue r.1 k) = 0 by rw [d]; ring]

theorem prefix_step (rs : Ramps) (k : Nat) :
    prefixMass rs (k+1) = prefixMass rs k+bucketMass rs (k+1) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [prefixMass,bucketMass,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : r.1 ≤ k
    · have still : r.1 ≤ k+1 := by omega
      have away : r.1 ≠ k+1 := by omega
      simp [h,still,away]
      omega
    · by_cases hit : r.1=k+1
      · simp [hit]
        omega
      · have away : ¬ r.1 ≤ k+1 := by omega
        simp [h,hit,away]
        omega

theorem prefix_mono (rs : Ramps) {k l : Nat} (h : k ≤ l) :
    prefixMass rs k ≤ prefixMass rs l := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [prefixMass,List.map_cons,List.sum_cons] at ih ⊢
    by_cases p : r.1 ≤ k
    · have q : r.1 ≤ l := by omega
      simp [p,q,ih]
    · simp [p]
      omega

def SquareProfile (rs : Ramps) (R : Nat) : Prop :=
  ∀ k ≤ R, profile rs k = -(slope rs:Int)*(k:Int)^2

theorem square_prefix_iff (rs : Ramps) (R : Nat) :
    SquareProfile rs R ↔ ∀ k < R, prefixMass rs k = slope rs*(2*k+1) := by
  constructor
  · intro sq k hk
    have d := profile_difference rs k
    rw [sq (k+1) (by omega),sq k (by omega)] at d
    have ident : -(slope rs:Int)*((k+1:Nat):Int)^2+ (slope rs:Int)*(k:Int)^2 =
        -(slope rs:Int)*(2*(k:Int)+1) := by push_cast; ring
    have e : (prefixMass rs k:Int) = (slope rs:Int)*(2*(k:Int)+1) := by linarith only [d,ident]
    exact_mod_cast e
  · intro h k hk
    induction k with
    | zero => simp [profile_zero]
    | succ k ih =>
      have d := profile_difference rs k
      rw [h k (by omega),ih (by omega)] at d
      push_cast at d ⊢
      linarith only [d,show -(slope rs:Int)*(k:Int)^2-(slope rs:Int)*(2*(k:Int)+1) =
        -(slope rs:Int)*(k+1)^2 by ring]

theorem square_bucket_iff (rs : Ramps) (R : Nat) :
    SquareProfile rs R ↔ ∀ k, 0 < k → k < R → bucketMass rs k = 2*slope rs := by
  rw [square_prefix_iff]
  constructor
  · intro h k positive inside
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have d := prefix_step rs j
    rw [h j (by omega),h (j+1) inside] at d
    have rewrite : slope rs*(2*(j+1)+1) = slope rs*(2*j+1)+2*slope rs := by ring
    rw [rewrite] at d
    exact (Nat.add_left_cancel d).symm
  · intro h k hk
    induction k with
    | zero => simp [slope]
    | succ k ih =>
      rw [prefix_step,ih (by omega),h (k+1) (by omega) hk]
      ring

theorem square_zero_slope_iff (rs : Ramps) (R : Nat) (q : slope rs = 0) :
    SquareProfile rs R ↔ prefixMass rs (R-1) = 0 := by
  rw [square_prefix_iff]
  constructor
  · intro h
    by_cases zero : R=0
    · simpa [zero,slope] using q
    · simpa [q] using h (R-1) (by omega)
  · intro h k hk
    have le := prefix_mono rs (show k ≤ R-1 by omega)
    simp [q]
    omega

theorem bucket_positive (rs : Ramps) (k : Nat) :
    0 < bucketMass rs k ↔ ∃ r ∈ rs, r.1=k ∧ 0 < r.2 := by
  induction rs with
  | nil => simp [bucketMass]
  | cons r rs ih =>
    simp only [bucketMass,List.map_cons,List.sum_cons,List.mem_cons] at ih ⊢
    by_cases h : r.1=k
    · simp only [h,ite_true]
      constructor
      · intro p
        by_cases pos : 0 < r.2
        · exact ⟨r,Or.inl rfl,h,pos⟩
        · obtain ⟨s,hs,hk,hp⟩ := ih.mp (by omega)
          exact ⟨s,Or.inr hs,hk,hp⟩
      · rintro ⟨s,hs,hk,hp⟩
        rcases hs with rfl | hs
        · omega
        · have h := ih.mpr ⟨s,hs,hk,hp⟩
          omega
    · simp only [h,ite_false,zero_add]
      constructor
      · intro p
        obtain ⟨s,hs,hk,hp⟩ := ih.mp p
        exact ⟨s,Or.inr hs,hk,hp⟩
      · rintro ⟨s,hs,hk,hp⟩
        rcases hs with rfl | hs
        · contradiction
        · exact ih.mpr ⟨s,hs,hk,hp⟩

def interiorKeys (rs : Ramps) (R : Nat) : List Nat :=
  ((rs.filter fun r => decide (0 < r.1 ∧ r.1 < R ∧ 0 < r.2)).map Prod.fst).dedup

theorem interior_keys (rs : Ramps) (R k : Nat) :
    k ∈ interiorKeys rs R ↔ 0 < k ∧ k < R ∧ 0 < bucketMass rs k := by
  unfold interiorKeys
  rw [List.mem_dedup,bucket_positive]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨seen,cond⟩ := List.mem_filter.mp hr
    have test := of_decide_eq_true cond
    exact ⟨test.1,test.2.1,r,seen,rfl,test.2.2⟩
  · rintro ⟨positive,inside,r,seen,eq,hp⟩
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨seen,by simp [eq,positive,inside,hp]⟩,eq⟩

def squareCheck (p : ProfileRequest) : Bool :=
  if p.2 = 0 then true
  else if slope p.1 = 0 then prefixMass p.1 (p.2-1) == 0
  else let keys := interiorKeys p.1 p.2
       (keys.length == p.2-1) && keys.all (fun k => bucketMass p.1 k == 2*slope p.1)

theorem square_check_exact (p : ProfileRequest) : squareCheck p = true ↔ SquareProfile p.1 p.2 := by
  rcases p with ⟨rs,R⟩
  by_cases zero : R=0
  · subst R
    simp [squareCheck,square_bucket_iff]
  · by_cases q : slope rs=0
    · simp [squareCheck,zero,q,square_zero_slope_iff rs R q]
    · rw [square_bucket_iff]
      let keys := interiorKeys rs R
      have nd : keys.Nodup := List.nodup_dedup _
      have subset : keys.toFinset ⊆ Finset.Ico 1 R := by
        intro k hk
        have h := (interior_keys rs R k).mp (List.mem_toFinset.mp hk)
        exact Finset.mem_Ico.mpr ⟨by omega,h.2.1⟩
      have keyCard : keys.toFinset.card = keys.length := List.toFinset_card_of_nodup nd
      simp only [squareCheck,zero,q,ite_false,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
      change (keys.length=R-1 ∧ ∀ k ∈ keys, bucketMass rs k=2*slope rs) ↔ _
      constructor
      · rintro ⟨len,all⟩ k pos inside
        have eq : keys.toFinset=Finset.Ico 1 R := by
          apply Finset.eq_of_subset_of_card_le subset
          rw [keyCard,len,Nat.card_Ico]
        apply all
        exact List.mem_toFinset.mp (eq.symm ▸ Finset.mem_Ico.mpr ⟨by omega,inside⟩)
      · intro h
        have eq : keys.toFinset=Finset.Ico 1 R := by
          apply Finset.Subset.antisymm subset
          intro k hk
          have mem := Finset.mem_Ico.mp hk
          have pos : 0 < k := by omega
          have mass := h k pos mem.2
          exact List.mem_toFinset.mpr ((interior_keys rs R k).mpr ⟨pos,mem.2,by omega⟩)
        constructor
        · rw [← keyCard,eq,Nat.card_Ico]
        · intro k hk
          have e := (interior_keys rs R k).mp hk
          exact h k e.1 e.2.1

#print axioms profile_difference
#print axioms square_bucket_iff
#print axioms square_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

