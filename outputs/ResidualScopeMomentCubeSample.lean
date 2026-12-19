import ResidualScopeMomentBall
import ResidualScopeClauseHull

/-! Resetting fixed coordinates is affine on the degree-bounded moment space. -/
namespace CanonicalResidual.PinSummary.MomentBall

open Cslib.Logic.PL
open ClauseHull (taut bad bad_iff names mem_names base base_at_lit taut_bad_empty)
open Partial (signed)
open scoped BigOperators

def force {n : Nat} (s : Finset (Fin n)) (b a : Row n) : Row n :=
  fun i => if i ∈ s then b i else a i

theorem force_image {n : Nat} (s : Finset (Fin n)) (b : Row n) :
    force s b '' Set.univ = signed s b := by
  ext a
  constructor
  · rintro ⟨x,_,rfl⟩ i used
    simp [force,used]
  · intro yes
    refine ⟨a,Set.mem_univ _,funext fun i => ?_⟩
    by_cases used : i ∈ s
    · simpa [force,used] using (yes i used).symm
    · simp [force,used]

private def resetCoord {n d : Nat} (s : Finset (Fin n)) (b : Row n) (q : Monomial n d) :
    Moments n d →ᵃ[Field] Field :=
  if ∃ i ∈ q.val, i ∈ s ∧ b i = false then AffineMap.const Field _ 0
  else if nonempty : q.val \ s ≠ ∅ then
    AffineMap.proj (k := Field) (⟨q.val \ s,nonempty,
      (Finset.card_le_card Finset.sdiff_subset).trans q.property.2⟩ : Monomial n d)
  else AffineMap.const Field _ 1

def reset {n d : Nat} (s : Finset (Fin n)) (b : Row n) :
    Moments n d →ᵃ[Field] Moments n d where
  toFun m q := resetCoord s b q m
  linear := LinearMap.pi (fun q => (resetCoord s b q).linear)
  map_vadd' p v := funext fun q => (resetCoord s b q).map_vadd p v

theorem reset_exact {n d : Nat} (s : Finset (Fin n)) (b a : Row n) :
    reset s b (monomialFeatures n d a) = monomialFeatures n d (force s b a) := by
  classical
  funext q
  change resetCoord s b q (monomialFeatures n d a) = ∏ i ∈ q.val, encodeBit (force s b a i)
  by_cases kill : ∃ i ∈ q.val, i ∈ s ∧ b i = false
  · obtain ⟨i,used,fixed,zero⟩ := kill
    have gone : encodeBit (force s b a i) = 0 := by simp [force,fixed,zero,encodeBit]
    have prod_zero := Finset.prod_eq_zero (f := fun j => encodeBit (force s b a j)) used gone
    have impossible : ∃ j ∈ q.val, j ∈ s ∧ b j = false := ⟨i,used,fixed,zero⟩
    simp [resetCoord,impossible,prod_zero]
  · have apart : Disjoint (q.val \ s) (q.val ∩ s) := by
      apply Finset.disjoint_left.mpr
      intro i left right
      exact (Finset.mem_sdiff.mp left).2 (Finset.mem_inter.mp right).2
    have covers : (q.val \ s) ∪ (q.val ∩ s) = q.val := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have ones : (∏ i ∈ q.val ∩ s, encodeBit (force s b a i)) = 1 := by
      apply Finset.prod_eq_one
      intro i used
      obtain ⟨hq,hs⟩ := Finset.mem_inter.mp used
      have yes : b i = true := Bool.eq_true_of_not_eq_false (fun no => kill ⟨i,hq,hs,no⟩)
      simp [force,hs,yes,encodeBit]
    have reads : (∏ i ∈ q.val \ s, encodeBit (force s b a i)) =
        ∏ i ∈ q.val \ s, encodeBit (a i) := by
      apply Finset.prod_congr rfl
      intro i used
      simp [force,(Finset.mem_sdiff.mp used).2]
    have reduced : (∏ i ∈ q.val, encodeBit (force s b a i)) =
        ∏ i ∈ q.val \ s, encodeBit (a i) := by
      calc
        _ = ∏ i ∈ (q.val \ s) ∪ (q.val ∩ s), encodeBit (force s b a i) :=
          congrArg (fun t : Finset (Fin n) => ∏ i ∈ t, encodeBit (force s b a i)) covers.symm
        _ = _ := by rw [Finset.prod_union apart,ones,mul_one,reads]
    rw [reduced]
    by_cases empty : q.val \ s = ∅
    · simp [resetCoord,kill,empty]
    · simp [resetCoord,kill,empty,monomialFeatures]

theorem map_force {n d : Nat} (s : Finset (Fin n)) (b : Row n) (rows : Set (Row n)) :
    summary (monomialFeatures n d) (force s b '' rows) =
      (summary (monomialFeatures n d) rows).map (reset s b) := by
  have eq : monomialFeatures n d ∘ force s b = reset s b ∘ monomialFeatures n d :=
    funext fun a => (reset_exact s b a).symm
  rw [summary,summary,AffineSubspace.map_span,← Set.image_comp,← Set.image_comp,eq]

theorem sampled_cube_exact {n d : Nat} (s : Finset (Fin n)) (b center : Row n) :
    summary (monomialFeatures n d) (force s b '' ball center d) =
      summary (monomialFeatures n d) (signed s b) := by
  have full : summary (monomialFeatures n d) (Set.univ : Set (Row n)) = ⊤ :=
    ball_in_falsifiers_forces_full center (Set.subset_univ _)
  rw [map_force,ball_spans,← force_image,map_force,full]

private theorem bad_eq_signed {n : Nat} {r : Clause (Fin n)} (clean : taut r = false) :
    bad r = signed (names r) (base r) := by
  ext a
  rw [bad_iff]
  constructor
  · intro no i chosen
    obtain ⟨l,used,rfl⟩ := mem_names.mp chosen
    exact (no l used).trans (base_at_lit clean used).symm
  · intro yes l hl
    exact (yes l.1 (mem_names.mpr ⟨l,hl,rfl⟩)).trans (base_at_lit clean hl)

def falsifiers {n : Nat} (f : CNF (Fin n)) : Set (Row n) := {a | f.eval a = false}

private theorem falsifiers_exact {n : Nat} (f : CNF (Fin n)) (a : Row n) :
    a ∈ falsifiers f ↔ ∃ r ∈ f, taut r = false ∧ a ∈ bad r := by
  classical
  constructor
  · intro fails
    have no : ¬ ∀ r ∈ f, r.eval a = true := fun all => Bool.false_ne_true
      (fails.symm.trans ((CNF.eval_eq_true_iff _ _).mpr all))
    push Not at no
    obtain ⟨r,seen,reject⟩ := no
    have false_ : a ∈ bad r := Bool.eq_false_of_not_eq_true reject
    have clean : taut r = false := by
      cases test : taut r
      · rfl
      · rw [taut_bad_empty test] at false_
        exact false_.elim
    exact ⟨r,seen,clean,false_⟩
  · rintro ⟨r,seen,_,badRow⟩
    change f.eval a = false
    apply Bool.eq_false_of_not_eq_true
    intro yes
    exact Bool.false_ne_true (badRow.symm.trans ((CNF.eval_eq_true_iff _ _).mp yes r seen))

def samples {n : Nat} (f : CNF (Fin n)) (center : Row n) (d : Nat) : Set (Row n) :=
  {a | ∃ r ∈ f, taut r = false ∧ a ∈ force (names r) (base r) '' ball center d}

theorem genuine_samples {n d : Nat} (f : CNF (Fin n)) (center : Row n) :
    samples f center d ⊆ falsifiers f := by
  rintro a ⟨r,seen,clean,x,used,rfl⟩
  apply (falsifiers_exact f _).mpr
  refine ⟨r,seen,clean,?_⟩
  rw [bad_eq_signed clean,← force_image]
  exact ⟨x,Set.mem_univ _,rfl⟩

theorem sampled_falsifier_hull {n d : Nat} (f : CNF (Fin n)) (center : Row n) :
    summary (monomialFeatures n d) (samples f center d) =
      summary (monomialFeatures n d) (falsifiers f) := by
  apply le_antisymm
  · exact affineSpan_mono Field (Set.image_mono (genuine_samples f center))
  · apply affineSpan_le.mpr
    rintro _ ⟨a,rejected,rfl⟩
    obtain ⟨r,seen,clean,local_⟩ := (falsifiers_exact f a).mp rejected
    rw [bad_eq_signed clean] at local_
    have inside : monomialFeatures n d a ∈ summary (monomialFeatures n d) (signed (names r) (base r)) :=
      subset_affineSpan Field _ ⟨a,local_,rfl⟩
    rw [← sampled_cube_exact (names r) (base r) center] at inside
    have offer : force (names r) (base r) '' ball center d ⊆ samples f center d :=
      fun _ used => ⟨r,seen,clean,used⟩
    exact affineSpan_mono Field (Set.image_mono offer) inside

private def twoUnits : CNF (Fin 2) := [[(0,true)],[(1,true)]]

theorem two_units_quadratic_proper :
    summary (monomialFeatures 2 2) (falsifiers twoUnits) ≠ ⊤ := by
  intro full
  let pins : Partial.SmallSupport 2 2 := ⟨Finset.univ,by decide⟩
  let allTrue : Row 2 := fun _ => true
  have m : monomialFeatures 2 2 allTrue ∈ summary (monomialFeatures 2 2) (falsifiers twoUnits) := by
    rw [full]
    exact AffineSubspace.mem_top Field _ _
  have one : Partial.pinFunctional pins allTrue (monomialFeatures 2 2 allTrue) = 1 :=
    (Partial.pinFunctional_values pins allTrue allTrue).1 (fun _ _ => rfl)
  obtain ⟨a,bad_,hits⟩ := (Partial.monomial_decoding (falsifiers twoUnits) pins allTrue).mp ⟨_,m,one⟩
  have zero : a 0 = true := hits 0 (Finset.mem_univ _)
  have one' : a 1 = true := hits 1 (Finset.mem_univ _)
  have good : twoUnits.eval a = true := by
    simp [twoUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval,zero,one']
  exact Bool.false_ne_true (bad_.symm.trans good)

end CanonicalResidual.PinSummary.MomentBall
