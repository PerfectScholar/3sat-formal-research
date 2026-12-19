import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitManyArmRestriction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

open OneSidedObjective
open scoped BigOperators

set_option maxHeartbeats 3500000

variable {α : Type} [Fintype α] [DecidableEq α]

def total (w : α → Int) : Int := ∑ i, w i

def outsideTotal (w : α → Int) (u : α) : Int := ∑ i ∈ Finset.univ.erase u, w i

def outsideField (w s : α → Int) (u : α) : Int := ∑ i ∈ Finset.univ.erase u, w i*s i

theorem total_split (w : α → Int) (u : α) : total w = outsideTotal w u+w u :=
  (Finset.sum_erase_add Finset.univ w (Finset.mem_univ u)).symm

theorem field_split (w s : α → Int) (u : α) : field w s = outsideField w s u + w u*s u :=
  (Finset.sum_erase_add Finset.univ (fun i => w i*s i) (Finset.mem_univ u)).symm

def pivotMatrix (a scale : Int) (w : α → Int) (u : α) (i j : α) : Int :=
  if i=u then if j=u then scale*(a-w u) else -(scale*w j) else 0

theorem pivot_matrix_eval (a scale : Int) (w s : α → Int) (u : α) :
    bilinear (pivotMatrix a scale w u) s s =
      scale*((a-w u)*s u^2-s u*outsideField w s u) := by
  unfold bilinear
  have one : ∀ i, (∑ j, pivotMatrix a scale w u i j*s i*s j) =
      if i=u then ∑ j, pivotMatrix a scale w u u j*s u*s j else 0 := by
    intro i
    by_cases hi : i=u
    · subst i
      simp
    · simp [pivotMatrix,hi]
  have reduction : (∑ i, ∑ j, pivotMatrix a scale w u i j*s i*s j) =
      ∑ i, if i=u then ∑ j, pivotMatrix a scale w u u j*s u*s j else 0 :=
    Finset.sum_congr rfl (fun i _ => one i)
  rw [reduction]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have diag := Finset.sum_erase_add Finset.univ
    (fun j => pivotMatrix a scale w u u j*s u*s j) (Finset.mem_univ u)
  rw [← diag]
  have rest : (∑ j ∈ Finset.univ.erase u, pivotMatrix a scale w u u j*s u*s j) =
      -(scale*s u)*outsideField w s u := by
    unfold outsideField
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have away := (Finset.mem_erase.mp hj).1
    simp [pivotMatrix,away]
    ring
  rw [rest]
  simp only [pivotMatrix,ite_true]
  ring

omit [Fintype α] in
theorem other_neighbor {u v z : α} (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) {i : α} :
    ∃ j, u ≠ j ∧ i ≠ j := by
  by_cases iv : i=v
  · exact ⟨z,uz,iv ▸ vz⟩
  · exact ⟨v,uv,iv⟩

theorem finite_star_necessary {a scale : Int} {w : α → Int} (nz : scale ≠ 0)
    (rep : QuadraticAtScale a w scale) (pos : ∀ i, 0 < w i) {u v z : α}
    (largest : ∀ i, w i ≤ w u) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    total w ≤ a ∨ (outsideTotal w u ≤ a ∧ a+outsideTotal w u ≤ w u) := by
  have bounds {i j : α} (ui : u ≠ i) (uj : u ≠ j) (ij : i ≠ j) :
      w u+w i+w j ≤ a ∨ (w i+w j ≤ a ∧ a+w i+w j ≤ w u) :=
    pivot_pair_bounds nz rep pos largest ui uj ij
  have positiveA : 0 < a := by have h := bounds uv uz vz; have p := pos v; have t := pos z; have q := pos u; omega
  obtain ⟨k,q,eq⟩ := rep
  obtain ⟨base,diag,pair⟩ := quadratic_samples eq
  have zeroK : k=0 := by rw [min_eq_left (by omega : 0 ≤ a),mul_zero] at base; exact base
  by_cases high : w u ≤ a
  · left
    have pairHigh (i j : α) (distinct : i ≠ j) : w i+w j ≤ a := by
      by_cases iu : i=u
      · subst i
        obtain ⟨t,ut,jt⟩ := other_neighbor uv uz vz (i:=j)
        have h := bounds distinct ut jt
        have p := pos t
        omega
      · by_cases ju : j=u
        · subst j
          obtain ⟨t,ut,it⟩ := other_neighbor uv uz vz (i:=i)
          have h := bounds (Ne.symm iu) ut it
          have p := pos t
          omega
        · have h := bounds (Ne.symm iu) (Ne.symm ju) distinct
          have p := pos u
          have p' := pos i
          have p'' := pos j
          omega
    have diag0 (i : α) : q i i=0 := by
      have h := diag i
      rw [zeroK,abs_of_nonneg (le_of_lt (pos i)),min_eq_left (by have h := largest i; omega),mul_zero,zero_add] at h
      omega
    have off0 (i j : α) (distinct : i ≠ j) : q i j+q j i=0 := by
      have h := pair i j distinct
      rw [zeroK,diag0 i,diag0 j,abs_of_nonneg (by have p := pos i; have t := pos j; omega),
        min_eq_left (by have p := pairHigh i j distinct; omega),mul_zero] at h
      omega
    have same : ∀ i j, q i j+q j i=(fun _ _ => (0:Int)) i j+(fun _ _ => (0:Int)) j i := by
      intro i j
      by_cases h : i=j
      · subst j
        simp [diag0]
      · simpa using off0 i j h
    have allOne : ∀ i : α, SpinValue ((fun _ : α => (1:Int)) i) := by intro i; simp [SpinValue]
    have e := eq (fun _ => 1) allOne
    rw [bilinear_symmetry_sum q (fun _ _ => 0) same,zeroK] at e
    simp [bilinear,boundary,field] at e
    have f : min 0 (a-|total w|)=0 := by
      apply mul_left_cancel₀ nz
      simpa [total] using e
    have totalPos : 0 ≤ total w := Finset.sum_nonneg (fun i _ => le_of_lt (pos i))
    rw [abs_of_nonneg totalPos] at f
    omega
  · right
    have lowPair {i j : α} (ui : u ≠ i) (uj : u ≠ j) (ij : i ≠ j) :
        w i+w j ≤ a ∧ a+w i+w j ≤ w u := by
      have h := bounds ui uj ij
      have p := pos i
      have t := pos j
      omega
    have lowOne {i : α} (ui : u ≠ i) : w i ≤ a ∧ a+w i ≤ w u := by
      obtain ⟨j,uj,ij⟩ := other_neighbor uv uz vz (i:=i)
      have h := lowPair ui uj ij
      have p := pos j
      omega
    have diagPivot : q u u=scale*(a-w u) := by
      have h := diag u
      rw [zeroK,abs_of_nonneg (le_of_lt (pos u)),min_eq_right (by omega),zero_add] at h
      exact h.symm
    have diagOther {i : α} (ui : u ≠ i) : q i i=0 := by
      have h := diag i
      rw [zeroK,abs_of_nonneg (le_of_lt (pos i)),min_eq_left (by have h := lowOne ui; omega),mul_zero,zero_add] at h
      omega
    have offPivot {i : α} (ui : u ≠ i) : q u i+q i u= -(scale*w i) := by
      have h := pair u i ui
      rw [zeroK,diagPivot,diagOther ui,abs_of_nonneg (by have p := pos u; have t := pos i; omega),
        min_eq_right (by have p := pos i; omega)] at h
      linarith only [h]
    have offOther {i j : α} (ui : u ≠ i) (uj : u ≠ j) (ij : i ≠ j) : q i j+q j i=0 := by
      have h := pair i j ij
      rw [zeroK,diagOther ui,diagOther uj,abs_of_nonneg (by have p := pos i; have t := pos j; omega),
        min_eq_left (by have p := lowPair ui uj ij; omega),mul_zero] at h
      omega
    have same : ∀ i j, q i j+q j i=pivotMatrix a scale w u i j+pivotMatrix a scale w u j i := by
      intro i j
      by_cases iu : i=u
      · subst i
        by_cases ju : j=u
        · subst j
          simp [pivotMatrix,diagPivot]
        · simpa [pivotMatrix,ju] using offPivot (Ne.symm ju)
      · by_cases ju : j=u
        · subst j
          have h := offPivot (Ne.symm iu)
          simp [pivotMatrix,iu]
          omega
        · by_cases ij : i=j
          · subst j
            simp [pivotMatrix,iu,diagOther (Ne.symm iu)]
          · simpa [pivotMatrix,iu,ju] using offOther (Ne.symm iu) (Ne.symm ju) ij
    let s : α → Int := fun i => if i=u then 1 else -1
    have valid : ∀ i, SpinValue (s i) := by intro i; by_cases h : i=u <;> simp [s,h,SpinValue]
    have su : s u=1 := by simp [s]
    have out : outsideField w s u = -outsideTotal w u := by
      unfold outsideField outsideTotal
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [s,(Finset.mem_erase.mp hi).1]
    have e := eq s valid
    rw [bilinear_symmetry_sum q (pivotMatrix a scale w u) same,pivot_matrix_eval,zeroK,zero_add,su,out] at e
    norm_num at e
    have f : boundary a w s = a-w u+outsideTotal w u := by
      have e' : scale*boundary a w s=scale*(a-w u+outsideTotal w u) := by simpa using e
      exact mul_left_cancel₀ nz e'
    have le0 : boundary a w s ≤ 0 := min_le_left .. 
    have maxAll : a+outsideTotal w u ≤ w u := by omega
    refine ⟨?_,maxAll⟩
    -- All outside spins can also align with each other while the pivot is zero.
    let t : α → Int := fun i => if i=u then 0 else 1
    have vt : ∀ i, SpinValue (t i) := by intro i; by_cases h : i=u <;> simp [t,h,SpinValue]
    have tu : t u=0 := by simp [t]
    have outT : outsideField w t u=outsideTotal w u := by
      unfold outsideField outsideTotal
      apply Finset.sum_congr rfl
      intro i hi
      simp [t,(Finset.mem_erase.mp hi).1]
    have eT := eq t vt
    rw [bilinear_symmetry_sum q (pivotMatrix a scale w u) same,pivot_matrix_eval,zeroK,zero_add,tu] at eT
    norm_num at eT
    have fT : boundary a w t=0 := by
      apply mul_left_cancel₀ nz
      simpa using eT
    unfold boundary at fT
    rw [field_split w t u,tu,outT,mul_zero,add_zero] at fT
    have outPos : 0 ≤ outsideTotal w u := Finset.sum_nonneg (fun i _ => le_of_lt (pos i))
    rw [abs_of_nonneg outPos] at fT
    omega

omit [Fintype α] [DecidableEq α] in
theorem weighted_field_bound (is : Finset α) (w s : α → Int) (pos : ∀ i, 0 < w i)
    (valid : ∀ i, SpinValue (s i)) :
    -(∑ i ∈ is, w i) ≤ ∑ i ∈ is, w i*s i ∧
      (∑ i ∈ is, w i*s i) ≤ ∑ i ∈ is, w i := by
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have p := pos i
    rcases valid i with h | h | h <;> rw [h] <;> norm_num <;> omega
  · apply Finset.sum_le_sum
    intro i _
    have p := pos i
    rcases valid i with h | h | h <;> rw [h] <;> norm_num <;> omega

theorem finite_star_sufficient {a : Int} {w : α → Int} (pos : ∀ i, 0 < w i) {u : α}
    (regime : total w ≤ a ∨ (outsideTotal w u ≤ a ∧ a+outsideTotal w u ≤ w u)) :
    QuadraticAtScale a w 1 := by
  rcases regime with high | low
  · refine ⟨0,fun _ _ => 0,?_⟩
    intro s valid
    have h := weighted_field_bound Finset.univ w s pos valid
    change -total w ≤ field w s ∧ field w s ≤ total w at h
    have absBound : |field w s| ≤ a := by rw [abs_le]; omega
    have nonneg : 0 ≤ a-|field w s| := by omega
    rw [boundary,min_eq_left nonneg]
    simp [bilinear]
  · refine ⟨0,pivotMatrix a 1 w u,?_⟩
    intro s valid
    have h := weighted_field_bound (Finset.univ.erase u) w s pos valid
    change -outsideTotal w u ≤ outsideField w s u ∧
      outsideField w s u ≤ outsideTotal w u at h
    have outpos : 0 ≤ outsideTotal w u := Finset.sum_nonneg (fun i _ => le_of_lt (pos i))
    rw [pivot_matrix_eval,boundary,field_split w s u]
    rcases valid u with value | value | value
    · rw [value]
      have neg : outsideField w s u+w u*(-1) ≤ 0 := by omega
      have active : a-|outsideField w s u+w u*(-1)| ≤ 0 := by rw [abs_of_nonpos neg]; omega
      rw [min_eq_right active,abs_of_nonpos neg]
      ring
    · rw [value]
      have absBound : |outsideField w s u+w u*0| ≤ a := by rw [abs_le]; omega
      rw [min_eq_left (by omega : 0 ≤ a-|outsideField w s u+w u*0|)]
      ring
    · rw [value]
      have nonneg : 0 ≤ outsideField w s u+w u*1 := by omega
      have active : a-|outsideField w s u+w u*1| ≤ 0 := by rw [abs_of_nonneg nonneg]; omega
      rw [min_eq_right active,abs_of_nonneg nonneg]
      ring

theorem finite_star_exact {a : Int} {w : α → Int} (pos : ∀ i, 0 < w i) {u v z : α}
    (largest : ∀ i, w i ≤ w u) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    (∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale a w scale) ↔
      total w ≤ a ∨ (outsideTotal w u ≤ a ∧ a+outsideTotal w u ≤ w u) := by
  constructor
  · rintro ⟨scale,nz,rep⟩
    exact finite_star_necessary nz rep pos largest uv uz vz
  · intro h
    exact ⟨1,by decide,finite_star_sufficient pos h⟩

#print axioms pivot_matrix_eval
#print axioms finite_star_necessary
#print axioms finite_star_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

