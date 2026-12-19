import ResidualSignedSingleSlackProjection

/-! Opposite rational profiles describe which rows may share positive slack. -/
namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib Cslib.Logic.PL Cslib.LinearAlgebra Matrix
open scoped BigOperators Matrix
open SingleSlack (Indices image_orthogonal transposed transposed_matrix leftBasis vector span_kernel_words)

set_option maxHeartbeats 500000

abbrev Profile := ℚ × List ℚ
abbrev Key := Bool × List ℚ

def pivot (r : List ℚ) : ℚ := (r.find? (· != 0)).getD 0

def profile (r : List ℚ) : Profile := let d := pivot r; (d,r.map (· / d))

def key (r : Profile) : Key := (decide (0 < r.1),r.2)

def oppositeKey (r : Profile) : Key := (!(key r).1,r.2)

def differentSide (a b : Profile) : Prop := a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ key b = oppositeKey a

def compat (a b : Profile) : Bool := a.1 != 0 && b.1 != 0 && key b == oppositeKey a

theorem compat_exact (a b : Profile) : compat a b = true ↔ differentSide a b := by
  simp [compat,differentSide,and_assoc]

theorem differentSide_symm {a b : Profile} (h : differentSide a b) : differentSide b a := by
  refine ⟨h.2.1,h.1,?_⟩
  have orient := congrArg Prod.fst h.2.2
  have normed := congrArg Prod.snd h.2.2
  apply Prod.ext
  · change (key a).1 = !(key b).1
    simp only [orient,oppositeKey,Bool.not_not]
  · exact normed.symm

theorem differentSide_key {a b c : Profile} (ab : differentSide a b) (ac : differentSide a c) : key b = key c :=
  ab.2.2.trans ac.2.2.symm

theorem differentSide_sameKey {a b c : Profile} (h : key a = key b) (nz : b.1 ≠ 0)
    (ac : differentSide a c) : differentSide b c := by
  refine ⟨nz,ac.2.1,ac.2.2.trans (Prod.ext ?_ ?_)⟩
  · exact congrArg Bool.not (congrArg Prod.fst h)
  · change a.2 = b.2
    exact congrArg (fun q : Key => q.2) h

theorem differentSide_not_self (a : Profile) : ¬ differentSide a a := by
  intro same
  have bit := congrArg Prod.fst same.2.2
  change (key a).1 = !(key a).1 at bit
  cases (key a).1 <;> simp_all

theorem pivot_eq_zero (r : List ℚ) : pivot r = 0 ↔ ∀ q ∈ r, q = 0 := by
  unfold pivot
  cases h : r.find? (· != 0) with
  | none =>
    have all := List.find?_eq_none.mp h
    simp only [Option.getD_none,true_iff]
    intro q hq
    simpa using all q hq
  | some v =>
    have nonzero : v ≠ 0 := by simpa using List.find?_some h
    have mem := List.mem_of_find?_eq_some h
    simp only [Option.getD_some,nonzero,false_iff]
    exact fun all => nonzero (all v mem)

private theorem pivot_scale (r : List ℚ) {c : ℚ} (hc : c ≠ 0) :
    pivot (r.map (c * ·)) = c * pivot r := by
  induction r with
  | nil => simp [pivot]
  | cons a r ih =>
    by_cases ha : a = 0
    · simp [pivot,ha] at ih ⊢
      exact ih
    · simp [pivot,ha,mul_ne_zero hc ha]

theorem profile_scale (r : List ℚ) {c : ℚ} (hc : c < 0) (hr : (profile r).1 ≠ 0) :
    differentSide (profile r) (profile (r.map (c * ·))) := by
  change pivot r ≠ 0 at hr
  have pp := pivot_scale r hc.ne
  have nz : c * pivot r ≠ 0 := mul_ne_zero hc.ne hr
  refine ⟨hr,by simpa only [profile,pp] using nz,?_⟩
  apply Prod.ext
  · change decide (0 < pivot (r.map (c * ·))) = (!decide (0 < pivot r))
    rw [pp]
    by_cases hp : 0 < pivot r
    · simp [hp,(mul_neg_of_neg_of_pos hc hp).not_gt]
    · simp [hp,mul_pos_of_neg_of_neg hc (lt_of_le_of_ne (le_of_not_gt hp) hr)]
  · change (r.map (c * ·)).map (· / pivot (r.map (c * ·))) = r.map (· / pivot r)
    rw [pp,List.map_map]
    apply List.map_congr_left
    intro a _
    change (c * a) / (c * pivot r) = a / pivot r
    exact mul_div_mul_left _ _ hc.ne

def sample (p : Problem) (i : Nat) : List ℚ := (leftBasis p).map (fun w => w.getD i 0)

def profiles (p : Problem) : List Profile := (List.range p.1.length).map (fun i => profile (sample p i))

def read (p : Problem) (i : Indices p) : Profile := profile (sample p i.val)

theorem profiles_length (p : Problem) : (profiles p).length = p.1.length := by simp [profiles]

theorem profiles_at (p : Problem) (i : Indices p) : (profiles p).getD i.val (0,[]) = read p i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [profiles_length] using i.isLt)]
  simp [profiles,read]

theorem vanishes_iff (p : Problem) (b : Indices p → ℚ) :
    (∃ x : Vec p, (table p).toMatrix *ᵥ x = b) ↔ ∀ w ∈ leftBasis p, ∑ i, b i * w.getD i.val 0 = 0 := by
  rw [image_orthogonal]
  constructor
  · intro char w hw
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
    have mem := Submodule.subset_span (R := ℚ) (Set.mem_range_self (f := fun i : Fin (leftBasis p).length =>
      vector (transposed p) (leftBasis p)[i.val]) (⟨k,hk⟩ : Fin (leftBasis p).length))
    change _ ∈ Submodule.span ℚ (Set.range (fun i : Fin (ratKernelBasis (transposed p)).length =>
      vector (transposed p) (ratKernelBasis (transposed p))[i.val])) at mem
    rw [span_kernel_words,LinearMap.mem_ker,Matrix.mulVecLin_apply,transposed_matrix] at mem
    have zero := char _ mem
    rw [dotProduct_comm] at zero
    exact zero
  · intro based y hy
    let prod : (Indices p → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ b
    have sub : Submodule.span ℚ (Set.range (fun i : Fin (leftBasis p).length => vector (transposed p) (leftBasis p)[i.val])) ≤
        LinearMap.ker prod := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact based _ (List.getElem_mem i.isLt))
    have inside : y ∈ Submodule.span ℚ (Set.range
        (fun i : Fin (ratKernelBasis (transposed p)).length => vector (transposed p) (ratKernelBasis (transposed p))[i.val])) := by
      rw [span_kernel_words,LinearMap.mem_ker,Matrix.mulVecLin_apply,transposed_matrix]
      exact hy
    rw [dotProduct_comm]
    exact sub inside

theorem zero_profile_iff_basis (p : Problem) (i : Indices p) : (read p i).1 = 0 ↔
    ∀ w ∈ leftBasis p, w.getD i.val 0 = 0 := by
  change pivot (sample p i.val) = 0 ↔ _
  rw [pivot_eq_zero]
  simp only [sample,List.forall_mem_map]

theorem zero_profile_iff (p : Problem) (i : Indices p) : (read p i).1 = 0 ↔
    ∃ x : Vec p, (table p).toMatrix *ᵥ x = Pi.single i 1 := by
  rw [← SingleSlack.free_exact,zero_profile_iff_basis]
  simp [SingleSlack.free]

def signedPair (p : Problem) (i j : Indices p) : Indices p → ℚ :=
  Pi.single i |(read p i).1|⁻¹ + Pi.single j |(read p j).1|⁻¹

private theorem paired_samples {p : Problem} {i j : Indices p}
    (h : (read p j).2 = (read p i).2) (hi : (read p i).1 ≠ 0) (hj : (read p j).1 ≠ 0) :
    ∀ w ∈ leftBasis p, w.getD j.val 0 = ((read p j).1 / (read p i).1) * w.getD i.val 0 := by
  have normed : ((leftBasis p).map fun w => w.getD j.val 0 / (read p j).1) =
      (leftBasis p).map fun w => w.getD i.val 0 / (read p i).1 := by
    dsimp only [read,profile,sample] at h ⊢
    rw [List.map_map,List.map_map] at h
    exact h
  intro w hw
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
  have coefficient (j : Indices p) : k < ((leftBasis p).map (fun w => w.getD j.val 0 / (read p j).1)).length :=
    by simpa only [List.length_map] using hk
  have same : (leftBasis p)[k].getD j.val 0 / (read p j).1 =
      (leftBasis p)[k].getD i.val 0 / (read p i).1 := by
    have both := congrArg (fun l : List ℚ => l[k]?) normed
    rw [List.getElem?_eq_getElem (coefficient j),List.getElem?_eq_getElem (coefficient i)] at both
    simpa only [List.getElem_map,Option.some.injEq] using both
  have rearrange (a b s t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (h : t / b = s / a) :
      t = (b / a) * s := by
    rw [div_mul_eq_mul_div,eq_div_iff ha]
    simpa only [mul_comm b s] using (div_eq_div_iff hb ha).mp h
  exact rearrange _ _ _ _ hi hj same

private theorem opposite_cancellation (a b v : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (bit : decide (0 < b) = !decide (0 < a)) :
    |a|⁻¹ * v + |b|⁻¹ * (b / a * v) = 0 := by
  by_cases ai : 0 < a
  · have bj : b < 0 := by
      have n : ¬0 < b := by simpa [ai] using bit
      exact lt_of_le_of_ne (le_of_not_gt n) hb
    rw [abs_of_pos ai,abs_of_neg bj]
    field_simp [ha,hb]
    ring
  · have an : a < 0 := lt_of_le_of_ne (le_of_not_gt ai) ha
    have bp : 0 < b := by simpa [ai] using bit
    rw [abs_of_neg an,abs_of_pos bp]
    field_simp [ha,hb]
    ring

private theorem sum_pair {n : Nat} (i j : Fin n) (a b : ℚ) (y : Fin n → ℚ) :
    (∑ k, (Pi.single i a + Pi.single j b : Fin n → ℚ) k * y k) = a * y i + b * y j := by
  change (Pi.single i a + Pi.single j b) ⬝ᵥ y = _
  rw [add_dotProduct,single_dotProduct,single_dotProduct]

theorem pair_in_image {p : Problem} {i j : Indices p} (h : differentSide (read p i) (read p j)) :
    ∃ x : Vec p, (table p).toMatrix *ᵥ x = signedPair p i j := by
  have kneq := h.1
  have jneq := h.2.1
  have same : (read p j).2 = (read p i).2 := congrArg (fun q : Key => q.2) h.2.2
  have bit : decide (0 < (read p j).1) = !decide (0 < (read p i).1) :=
    congrArg (fun q : Key => q.1) h.2.2
  rw [vanishes_iff]
  intro w hw
  have relation := paired_samples same kneq jneq w hw
  rw [signedPair,sum_pair,relation]
  exact opposite_cancellation (read p i).1 (read p j).1 (w.getD i.val 0) kneq jneq bit

private theorem feasible_pair_samples {p : Problem} {i j : Indices p} {t u : ℚ}
    (hj : 0 < u)
    (found : ∃ x : Vec p, (table p).toMatrix *ᵥ x = Pi.single i t + Pi.single j u) :
    sample p j.val = (sample p i.val).map ((-(t / u)) * ·) := by
  have equations := (vanishes_iff ..).mp found
  unfold sample
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw
  have eq := equations w hw
  rw [sum_pair] at eq
  have rearrange (a b : ℚ) (h : t * a + u * b = 0) : b = -(t / u) * a := by
    rw [neg_mul,div_mul_eq_mul_div,← neg_div,eq_div_iff hj.ne']
    linarith
  exact rearrange _ _ eq

theorem pair_pivots {p : Problem} {i j : Indices p} {t u : ℚ} (hi : 0 < t) (hj : 0 < u)
    (found : ∃ x : Vec p, (table p).toMatrix *ᵥ x = Pi.single i t + Pi.single j u) :
    (read p j).1 = -(t / u) * (read p i).1 := by
  change pivot (sample p j.val) = -(t / u) * pivot (sample p i.val)
  rw [feasible_pair_samples hj found,pivot_scale _ (neg_neg_of_pos (div_pos hi hj)).ne]

theorem pair_forces_opposite {p : Problem} {i j : Indices p} {t u : ℚ}
    (hi : 0 < t) (hj : 0 < u) (nz : (read p i).1 ≠ 0)
    (found : ∃ x : Vec p, (table p).toMatrix *ᵥ x = Pi.single i t + Pi.single j u) :
    differentSide (read p i) (read p j) := by
  change differentSide (profile (sample p i.val)) (profile (sample p j.val))
  rw [feasible_pair_samples hj found]
  exact profile_scale _ (neg_neg_of_pos (div_pos hi hj)) nz

#print axioms pivot_eq_zero
#print axioms zero_profile_iff
#print axioms pair_in_image
#print axioms pair_forces_opposite

end CanonicalResidual.SignedKernelAutarky.TwoSlack
