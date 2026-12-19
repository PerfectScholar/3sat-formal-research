import ResidualScopeMomentCofactorHull
import ResidualScopeMomentCofactorProfile
import ResidualScopeMomentCubeSample

/-! The cofactor certificate spaces admit exact constraint sets from small local samples. -/
namespace CanonicalResidual.PinSummary.MomentCofactor

open Cslib.Logic.PL
open Partial (supportRow SmallSupport)
open MomentBall (force translate ball samples falsifiers sampled_falsifier_hull)
open ClauseHull (taut names base)

noncomputable def sampleRows {n : Nat} (f : CNF (Fin n)) (center : Row n) (d : Nat) : Finset (Row n) := by
  classical
  exact ((f.toFinset.filter (fun r => taut r = false)) ×ˢ (Finset.univ : Finset (SmallSupport n d))).image
    (fun item => force (names item.1) (base item.1) (translate center (supportRow item.2.val)))

theorem sampleRows_eq {n : Nat} (f : CNF (Fin n)) (center : Row n) (d : Nat) :
    (↑(sampleRows f center d) : Set (Row n)) = samples f center d := by
  classical
  ext a
  constructor
  · intro used
    change a ∈ sampleRows f center d at used
    rw [sampleRows] at used
    obtain ⟨⟨r,s⟩,pair,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨seen,clean⟩ := Finset.mem_filter.mp (Finset.mem_product.mp pair).1
    exact ⟨r,List.mem_toFinset.mp seen,clean,_,⟨s,rfl⟩,rfl⟩
  · rintro ⟨r,seen,clean,_,⟨s,rfl⟩,rfl⟩
    change _ ∈ sampleRows f center d
    rw [sampleRows]
    exact Finset.mem_image.mpr ⟨(r,s),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr seen,clean⟩,Finset.mem_univ _⟩,rfl⟩

theorem sampleRows_count {n : Nat} (f : CNF (Fin n)) (center : Row n) (d : Nat) :
    (sampleRows f center d).card ≤ f.length * Fintype.card (SmallSupport n d) := by
  classical
  unfold sampleRows
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (List.toFinset_card_le f))

theorem vanishes_iff_read_on_span {n d : Nat} {p : Polynomial (Fin n)}
    (small : DegreeLE d p) (rows : Set (Row n)) :
    Vanishes (supportRow ⁻¹' rows) p ↔
      ∀ m ∈ summary (monomialFeatures n d) rows, read p m = 0 := by
  constructor
  · intro all
    have inside : summary (monomialFeatures n d) rows ≤
        ({(0 : Field)} : AffineSubspace Field Field).comap (read p) := by
      apply affineSpan_le.mpr
      rintro _ ⟨a,seen,rfl⟩
      apply AffineSubspace.mem_comap.mpr
      apply (AffineSubspace.mem_singleton_iff (k := Field) _ _).mpr
      rw [read_eval small]
      exact all _ (by change supportRow (trueSupport a) ∈ rows; simpa using seen)
    exact fun m hm => AffineSubspace.eq_of_mem_singleton (AffineSubspace.mem_comap.mp (inside hm))
  · intro all s used
    rw [← trueSupport_supportRow s,← read_eval small]
    exact all _ (subset_affineSpan Field _ ⟨_,used,rfl⟩)

theorem sample_certificate_space {n : Nat} (f : CNF (Fin n)) (center : Row n) (d : Nat) :
    certificateSpace d (supportRow ⁻¹' (↑(sampleRows f center d) : Set (Row n))) =
      certificateSpace d (supportRow ⁻¹' falsifiers f) := by
  ext p
  change (DegreeLE d p ∧ Vanishes (supportRow ⁻¹' (↑(sampleRows f center d) : Set (Row n))) p) ↔
    (DegreeLE d p ∧ Vanishes (supportRow ⁻¹' falsifiers f) p)
  by_cases small : DegreeLE d p
  · simp only [small,true_and]
    rw [vanishes_iff_read_on_span small,vanishes_iff_read_on_span small,sampleRows_eq,sampled_falsifier_hull]
  · simp [small]

end CanonicalResidual.PinSummary.MomentCofactor
