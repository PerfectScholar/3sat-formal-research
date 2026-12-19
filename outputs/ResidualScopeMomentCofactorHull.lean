import ResidualScopeMomentCofactor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Nonzero Boolean certificates are precisely affine separators from the falsifier moments. -/
namespace CanonicalResidual.PinSummary.MomentCofactor

open scoped BigOperators
open MomentBall (Moments)
open Partial (supportRow)

def trueSupport {n : Nat} (a : Row n) : Finset (Fin n) := Finset.univ.filter (fun i => a i)

@[simp] theorem trueSupport_supportRow {n : Nat} (s : Finset (Fin n)) :
    trueSupport (supportRow s) = s := by ext; simp [trueSupport,supportRow]

@[simp] theorem supportRow_trueSupport {n : Nat} (a : Row n) :
    supportRow (trueSupport a) = a := by
  funext i
  cases bit : a i <;> simp [supportRow,trueSupport,bit]

private theorem monomial_gate {n d : Nat} (q : Monomial n d) (a : Row n) :
    monomialFeatures n d a q = if q.val ⊆ trueSupport a then 1 else 0 := by
  classical
  unfold monomialFeatures
  split
  · rename_i within
    exact Finset.prod_eq_one (fun i used => by
      have one : a i = true := by simpa [trueSupport] using within used
      simp [encodeBit,one])
  · rename_i outside
    have missing : ∃ i ∈ q.val, i ∉ trueSupport a := by
      by_contra no
      push Not at no
      exact outside (fun {i} h => no i h)
    obtain ⟨i,used,no⟩ := missing
    have zero : a i = false := Bool.eq_false_of_not_eq_true (by simpa [trueSupport] using no)
    exact Finset.prod_eq_zero used (by simp [encodeBit,zero])

noncomputable def read {n d : Nat} (p : Polynomial (Fin n)) : Moments n d →ᵃ[Field] Field :=
  (∑ q : Monomial n d, p q.val • AffineMap.proj (k := Field) q) + AffineMap.const Field _ (p ∅)

private theorem read_apply {n d : Nat} (p : Polynomial (Fin n)) (m : Moments n d) :
    read p m = (∑ q : Monomial n d, p q.val * m q) + p ∅ := by
  have distribute (s : Finset (Monomial n d)) :
      (∑ q ∈ s, p q.val • (AffineMap.proj (k := Field) q : Moments n d →ᵃ[Field] Field)) m =
        ∑ q ∈ s, p q.val * m q := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s absent ih =>
      rw [Finset.sum_insert absent,Finset.sum_insert absent]
      change _ + (∑ j ∈ s, p j.val • (AffineMap.proj (k := Field) j : Moments n d →ᵃ[Field] Field)) m = _
      rw [ih]
      rfl
  change (∑ q : Monomial n d, p q.val • (AffineMap.proj (k := Field) q : Moments n d →ᵃ[Field] Field)) m + p ∅ = _
  rw [distribute]

theorem read_eval {n d : Nat} {p : Polynomial (Fin n)} (small : DegreeLE d p) (a : Row n) :
    read p (monomialFeatures n d a) = eval p (trueSupport a) := by
  classical
  let S := trueSupport a
  let kept := (S.powerset.erase ∅).filter (fun t => t.card ≤ d)
  have filterSum :
      (∑ q : Monomial n d, (if q.val ⊆ S then p q.val else 0)) = ∑ t ∈ kept, p t := by
    have all : (Finset.univ : Finset (Monomial n d)) =
        Finset.univ.subtype (fun t : Finset (Fin n) => t ≠ ∅ ∧ t.card ≤ d) := by ext; simp
    rw [all,Finset.sum_subtype_eq_sum_filter (fun t : Finset (Fin n) => if t ⊆ S then p t else 0),
      ← Finset.sum_filter]
    congr 1
    ext t
    simp only [kept,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_powerset]
    tauto
  have trim : (∑ t ∈ kept, p t) = ∑ t ∈ S.powerset.erase ∅, p t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t seen missed
    apply small
    exact Nat.lt_of_not_ge (fun ok => missed (Finset.mem_filter.mpr ⟨seen,ok⟩))
  rw [read_apply]
  simp_rw [monomial_gate,show trueSupport a = S from rfl,mul_ite,mul_one,mul_zero]
  rw [filterSum,trim]
  exact Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset S))

noncomputable def coefficients {n d : Nat} (f : Moments n d →ᵃ[Field] Field) : Polynomial (Fin n) :=
  fun s => if h : s ≠ ∅ ∧ s.card ≤ d then f.linear (Pi.single (⟨s,h⟩ : Monomial n d) 1)
    else if s = ∅ then f 0 else 0

theorem coefficients_degree {n d : Nat} (f : Moments n d →ᵃ[Field] Field) :
    DegreeLE d (coefficients f) := by
  intro s high
  have no : ¬ (s ≠ ∅ ∧ s.card ≤ d) := fun h => Nat.not_le_of_lt high h.2
  have nonempty : s ≠ ∅ := fun h => by simp [h] at high
  rw [coefficients,dite_eq_right no,ite_eq_right nonempty]

theorem read_coefficients {n d : Nat} (f : Moments n d →ᵃ[Field] Field) (m : Moments n d) :
    read (coefficients f) m = f m := by
  classical
  have comp (q : Monomial n d) :
      coefficients f q.val * m q = f.linear (Pi.single q (m q)) := by
    rw [coefficients,dite_eq_left q.property]
    have smul : m q • (Pi.single q 1 : Moments n d) = Pi.single q (m q) := by
      ext j
      by_cases eq : j = q <;> simp [eq]
    rw [← smul,map_smul]
    exact mul_comm _ _
  rw [read_apply]
  simp_rw [comp]
  rw [← map_sum,LinearMap.sum_single_apply]
  have value := f.map_vadd (0 : Moments n d) m
  change f (m + 0) = f.linear m + f 0 at value
  simpa [coefficients] using value.symm

private theorem separation {n d : Nat} (A : AffineSubspace Field (Moments n d)) {x : Moments n d}
    (outside : x ∉ A) :
    ∃ f : Moments n d →ᵃ[Field] Field, (∀ y ∈ A, f y = 0) ∧ f x ≠ 0 := by
  classical
  by_cases somePoint : ∃ y, y ∈ A
  · obtain ⟨c,hc⟩ := somePoint
    have off : x - c ∉ A.direction := fun inc =>
      outside ((A.vsub_right_mem_direction_iff_mem hc x).mp inc)
    have existsForm : ∃ h ∈ A.direction.dualAnnihilator, h (x - c) ≠ 0 := by
      by_contra no
      apply off
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.direction (x - c)).mp
      intro h used
      by_contra nz
      exact no ⟨h,used,nz⟩
    obtain ⟨h,used,nz⟩ := existsForm
    let f := h.toAffineMap - AffineMap.const Field _ (h c)
    refine ⟨f,?_,?_⟩
    · intro y hy
      change h y - h c = 0
      rw [← map_sub]
      exact (Submodule.mem_dualAnnihilator h).mp used (y-c) (AffineSubspace.vsub_mem_direction hy hc)
    · change h x - h c ≠ 0
      rwa [← map_sub]
  · exact ⟨AffineMap.const Field _ 1,fun y hy => (somePoint ⟨y,hy⟩).elim,one_ne_zero⟩

theorem certificate_iff_proper_hull {n d : Nat} (bad : Set (Row n)) :
    HasCertificate d (supportRow ⁻¹' bad) ↔ summary (monomialFeatures n d) bad ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨p,small,zeros,s,hit⟩ full
    have inside : summary (monomialFeatures n d) bad ≤
        ({(0 : Field)} : AffineSubspace Field Field).comap (read p) := by
      apply affineSpan_le.mpr
      rintro _ ⟨a,used,rfl⟩
      apply AffineSubspace.mem_comap.mpr
      apply (AffineSubspace.mem_singleton_iff (k := Field) _ _).mpr
      rw [read_eval small]
      exact zeros _ (by change supportRow (trueSupport a) ∈ bad; simpa using used)
    have own : monomialFeatures n d (supportRow s) ∈ summary (monomialFeatures n d) bad := by
      rw [full]
      exact AffineSubspace.mem_top Field _ _
    have zero := AffineSubspace.eq_of_mem_singleton (AffineSubspace.mem_comap.mp (inside own))
    rw [read_eval small,trueSupport_supportRow] at zero
    exact hit zero
  · intro proper
    have separated : ∃ a : Row n, monomialFeatures n d a ∉ summary (monomialFeatures n d) bad := by
      by_contra! no
      apply proper
      apply top_unique
      rw [← MomentBall.ball_spans (d := d) (fun _ : Fin n => false)]
      apply affineSpan_le.mpr
      rintro _ ⟨a,_,rfl⟩
      exact no a
    obtain ⟨a,off⟩ := separated
    obtain ⟨f,zeros,nz⟩ := separation _ off
    refine ⟨coefficients f,coefficients_degree f,?_,trueSupport a,?_⟩
    · intro t used
      rw [← trueSupport_supportRow t,← read_eval (coefficients_degree f),read_coefficients]
      exact zeros _ (subset_affineSpan Field _ ⟨_,used,rfl⟩)
    · rwa [← read_eval (coefficients_degree f),read_coefficients]

end CanonicalResidual.PinSummary.MomentCofactor
