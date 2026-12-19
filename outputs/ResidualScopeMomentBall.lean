import ResidualScopePartialPinUpper

/-! The samples within radius d of any Boolean assignment span every degree-d moment. -/
namespace CanonicalResidual.PinSummary.MomentBall

open Partial (HasHit SmallSupport positive signed supportRow support_independent smallSupports_count
  monomial_decoding pinFunctional pinFunctional_values)

abbrev Moments (n d : Nat) := Monomial n d → Field

def translate {n : Nat} (center change : Row n) : Row n := fun i => center i ^^ change i

def ball {n : Nat} (center : Row n) (d : Nat) : Set (Row n) :=
  Set.range (fun s : SmallSupport n d => translate center (supportRow s.val))

theorem translated_pins {n : Nat} (center change : Row n) (s : Finset (Fin n)) :
    translate center change ∈ signed s (fun i => !center i) ↔ change ∈ positive s := by
  have bit : ∀ x y : Bool, (x ^^ y) = !x ↔ y = true := by decide
  change (∀ i ∈ s, (center i ^^ change i) = !center i) ↔ ∀ i ∈ s, change i = true
  simp only [bit]

theorem translated_basis {n d : Nat} (center : Row n) :
    AffineIndependent Field (fun s : SmallSupport n d => monomialFeatures n d (translate center (supportRow s.val))) := by
  let f : Features (Row n) (Monomial n d) := fun a => monomialFeatures n d (translate center a)
  apply support_independent f
  intro s inside
  let rows := translate center '' (positive s.val)ᶜ
  have read : f (supportRow s.val) ∈ summary (monomialFeatures n d) rows := by
    change _ ∈ affineSpan Field (monomialFeatures n d '' (translate center '' (positive s.val)ᶜ))
    rw [← Set.image_comp]
    exact inside
  have hit : translate center (supportRow s.val) ∈ signed s.val (fun i => !center i) :=
    (translated_pins ..).mpr (Partial.supportRow_positive_iff.mpr (fun _ h => h))
  obtain ⟨_,⟨a,miss,rfl⟩,hits⟩ := (monomial_decoding rows s (fun i => !center i)).mp
    ⟨_,read,(pinFunctional_values s _ _).1 hit⟩
  exact miss ((translated_pins ..).mp hits)

theorem ball_spans {n d : Nat} (center : Row n) :
    summary (monomialFeatures n d) (ball center d) = ⊤ := by
  rw [summary,ball,← Set.range_comp']
  apply (translated_basis center).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [Module.finrank_pi,smallSupports_count]

theorem ball_in_falsifiers_forces_full {n d : Nat} (center : Row n) {bad : Set (Row n)}
    (inside : ball center d ⊆ bad) : summary (monomialFeatures n d) bad = ⊤ := by
  apply top_unique
  rw [← ball_spans (d := d) center]
  exact affineSpan_mono Field (Set.image_mono inside)

theorem proper_hull_hits_every_ball {n d : Nat} (center : Row n) (bad : Set (Row n))
    (proper : summary (monomialFeatures n d) bad ≠ ⊤) :
    ∃ s : SmallSupport n d, translate center (supportRow s.val) ∉ bad := by
  classical
  by_contra missing
  apply proper (ball_in_falsifiers_forces_full center ?_)
  rintro _ ⟨s,rfl⟩
  by_contra no
  exact missing ⟨s,no⟩

end CanonicalResidual.PinSummary.MomentBall
