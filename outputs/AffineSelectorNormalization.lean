import AffineOverlapCompression
import AffineSelectorLower
import AffineVolumeSAT

/-! Realize the independent selector coordinates in the original witness
space. This transfers the exact normalized lower bound to all conflicting
pairs of affine row systems. -/

namespace AffineSelectorNormalization

open AffinePivotDefect AffineOverlapCompression AffineSelectorLower AffineDecisionElimination Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

private theorem glue_disjoint {L R : Submodule F₂ V}
    (apart : Disjoint L R) (left : Dual F₂ L) (right : Dual F₂ R) :
    ∃ together : Dual F₂ ↥(L ⊔ R),
      AffineScopeJoin.restrict le_sup_left together = left ∧
      AffineScopeJoin.restrict le_sup_right together = right := by
  apply AffineScopeJoin.glue
  ext u
  have zero : u.val = 0 := by
    have inside : u.val ∈ (⊥ : Submodule F₂ V) :=
      (show L ⊓ R ≤ ⊥ from apart.le_bot) u.property
    simpa only [Submodule.mem_bot] using inside
  have leftZero : Submodule.inclusion (inf_le_left : L ⊓ R ≤ L) u = 0 := Subtype.ext zero
  have rightZero : Submodule.inclusion (inf_le_right : L ⊓ R ≤ R) u = 0 := Subtype.ext zero
  simp [AffineScopeJoin.restrict, leftZero, rightZero]

private def observation (G L R : Submodule F₂ V) (selector : V) :
    Dual F₂ V →ₗ[F₂] Domain (Dual F₂ G × Dual F₂ L) (Dual F₂ R) :=
  ((Module.Dual.eval F₂ V selector).prod (G.dualRestrict.prod L.dualRestrict)).prod R.dualRestrict

private theorem accepts_iff_restriction (system : RowSystem V) (w : Dual F₂ V) :
    system.Accepts w ↔ system.rows.dualRestrict w = system.values :=
  ⟨fun values => LinearMap.ext values, fun eq row => LinearMap.congr_fun eq row⟩

private theorem observation_surjective (left right : RowSystem V) {L R : Submodule F₂ V}
    (rightIn : R ≤ right.rows)
    (apartL : Disjoint (overlap left right) L) (apartR : Disjoint (overlap left right) R)
    (leftSplit : overlap left right ⊔ L = left.rows)
    (selector : overlap left right) (selectorValue : difference left right selector = 1) :
    Function.Surjective (observation (agreement left right) L R selector.val) := by
  let T := overlap left right
  let d := difference left right
  let kernel := LinearMap.ker d
  let intoAgreement : kernel ≃ₗ[F₂] agreement left right := T.equivSubtypeMap kernel
  rintro ⟨⟨bit, common, leftPart⟩, rightPart⟩
  obtain ⟨extension, onKernel⟩ := Subspace.dualRestrict_surjective (W := kernel)
    (common.comp intoAgreement.toLinearMap)
  let onT : Dual F₂ T := extension + (bit - extension selector) • d
  have readsSelector : onT selector = bit := by
    change extension selector + (bit - extension selector) * d selector = bit
    rw [show d selector = 1 from selectorValue, mul_one, add_sub_cancel]
  have readsCommon (g : agreement left right) :
      onT ⟨g.val, agreement_le_overlap left right g.property⟩ = common g := by
    obtain ⟨original, hKernel, same⟩ := g.property
    let u : kernel := ⟨original, hKernel⟩
    have uEq : intoAgreement u = g := Subtype.ext same
    have hvalue := LinearMap.congr_fun onKernel u
    change extension original = common (intoAgreement u) at hvalue
    rw [uEq] at hvalue
    have inside : (⟨g.val, agreement_le_overlap left right g.property⟩ : T) = original :=
      Subtype.ext same.symm
    rw [inside]
    change extension original + (bit - extension selector) * d original = common g
    rw [show d original = 0 from LinearMap.mem_ker.mp hKernel, mul_zero, add_zero, hvalue]
  obtain ⟨onLeft, extendsT, extendsL⟩ := glue_disjoint apartL onT leftPart
  have apartAll : Disjoint (T ⊔ L) R := by
    rw [disjoint_iff_inf_le]
    intro u inside
    have overlapIn : u ∈ T := ⟨leftSplit ▸ inside.1, rightIn inside.2⟩
    have h : u ∈ T ⊓ R := ⟨overlapIn, inside.2⟩
    rwa [apartR.eq_bot] at h
  obtain ⟨onUnion, extendsLeft, extendsR⟩ := glue_disjoint apartAll onLeft rightPart
  obtain ⟨w, extendsUnion⟩ := Subspace.dualRestrict_surjective (W := (T ⊔ L) ⊔ R) onUnion
  have ambient (u : ↥((T ⊔ L) ⊔ R)) : w u.val = onUnion u := LinearMap.congr_fun extendsUnion u
  have readsLeft (u : ↥(T ⊔ L)) : w u.val = onLeft u :=
    (ambient (Submodule.inclusion le_sup_left u)).trans (LinearMap.congr_fun extendsLeft u)
  have readsT (u : T) : w u.val = onT u :=
    (readsLeft (Submodule.inclusion le_sup_left u)).trans (LinearMap.congr_fun extendsT u)
  have readsL (u : L) : w u.val = leftPart u :=
    (readsLeft (Submodule.inclusion le_sup_right u)).trans (LinearMap.congr_fun extendsL u)
  have readsR (u : R) : w u.val = rightPart u :=
    (ambient (Submodule.inclusion le_sup_right u)).trans (LinearMap.congr_fun extendsR u)
  refine ⟨w, Prod.ext (Prod.ext ((readsT selector).trans readsSelector) (Prod.ext ?_ ?_)) ?_⟩
  · ext g
    exact (readsT ⟨g.val, agreement_le_overlap left right g.property⟩).trans (readsCommon g)
  · exact LinearMap.ext readsL
  · exact LinearMap.ext readsR

private theorem opposite_values (a b : F₂) (conflicting : a - b = 1) :
    ∀ z : F₂, z + a = b ↔ z = 1 := by
  intro z
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    rcases bit_cases z with hz | hz <;> simp_all [show (1 : F₂) + 1 = 0 from by decide]

variable [FiniteDimensional F₂ V]

/-- Every conflicting pair admits the independent selector normal form on
    an affine section of the source witness space. Its arbitrary affine
    clause covers therefore need at least combined row rank minus one pieces. -/
theorem conflicting_overlap_cover_lower (left right : RowSystem V)
    (disagrees : difference left right ≠ 0)
    (parts : List (AffineUnionProjection.Flat (Dual F₂ V)))
    (exactCover : ∀ w, AffineUnionProjection.Covers parts w ↔
      ¬ (left.Accepts w ∨ right.Accepts w)) :
    finrank F₂ ↥(left.rows ⊔ right.rows) ≤ parts.length + 1 := by
  let T := overlap left right
  let G := agreement left right
  obtain ⟨L, leftIn, apartL, leftSplit⟩ := exists_private left.rows T inf_le_left
  obtain ⟨R, rightIn, apartR, rightSplit⟩ := exists_private right.rows T inf_le_right
  obtain ⟨selector, value⟩ := exists_selector left right disagrees
  let read := observation G L R selector.val
  have surjective : Function.Surjective read :=
    observation_surjective left right rightIn apartL apartR leftSplit selector value
  obtain ⟨sectionMap, sectionEq⟩ :=
    read.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surjective)
  let expectedL := (leftOnOverlap left right).values selector
  let expectedR := (rightOnOverlap left right).values selector
  let goodCommon : Dual F₂ G := (shared left right).values
  let goodLeft : Dual F₂ L := (left.restrict L leftIn).values
  let goodRight : Dual F₂ R := (right.restrict R rightIn).values
  let signature : Domain (Dual F₂ G × Dual F₂ L) (Dual F₂ R) :=
    ((expectedL, (goodCommon, goodLeft)), goodRight)
  let base := sectionMap signature
  have observed (x : Domain (Dual F₂ G × Dual F₂ L) (Dual F₂ R)) :
      read (sectionMap x + base) = x + signature := by
    rw [map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun sectionEq x)
      (LinearMap.congr_fun sectionEq signature)
  have normalForm (x : Domain (Dual F₂ G × Dual F₂ L) (Dual F₂ R)) :
      (left.Accepts (sectionMap x + base) ∨ right.Accepts (sectionMap x + base)) ↔
      SelectorAccepts x := by
    rcases x with ⟨⟨bit, common, privateL⟩, privateR⟩
    let w := sectionMap ((bit, (common, privateL)), privateR) + base
    have decoded := observed ((bit, (common, privateL)), privateR)
    have readBit : w selector.val = bit + expectedL := congrArg (fun p => p.1.1) decoded
    have readCommon : G.dualRestrict w = common + goodCommon := congrArg (fun p => p.1.2.1) decoded
    have leftDecoded : L.dualRestrict w = privateL + goodLeft := congrArg (fun p => p.1.2.2) decoded
    have rightDecoded : R.dualRestrict w = privateR + goodRight := congrArg Prod.snd decoded
    change (left.Accepts w ∨ right.Accepts w) ↔ SelectorAccepts ((bit, (common, privateL)), privateR)
    rw [selector_union_exact left right leftIn rightIn leftSplit rightSplit selector value]
    rw [accepts_iff_restriction, accepts_iff_restriction, accepts_iff_restriction]
    change (G.dualRestrict w = goodCommon ∧
      (w selector.val = expectedL → L.dualRestrict w = goodLeft) ∧
      (w selector.val = expectedR → R.dualRestrict w = goodRight)) ↔ _
    rw [readBit, readCommon, leftDecoded, rightDecoded,
      show (bit + expectedL = expectedR) ↔ bit = 1 from opposite_values _ _ value bit]
    rcases bit_cases bit with hb | hb <;> subst bit <;> simp [SelectorAccepts]
  let common := LinearMap.fst F₂ (Dual F₂ G) (Dual F₂ L)
  have lower := affine_selector_section_lower common sectionMap base parts (fun x => by
    rw [exactCover, normalForm]
    exact not_congr (selectorAccepts_iff_not_rejected x) |>.trans not_not)
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
    Subspace.dual_finrank_eq] at lower
  have commonDim := agreement_rank_of_difference_ne_zero left right disagrees
  have leftDim := Submodule.finrank_sup_add_finrank_inf_eq T L
  have rightDim := Submodule.finrank_sup_add_finrank_inf_eq T R
  have combinedDim := Submodule.finrank_sup_add_finrank_inf_eq left.rows right.rows
  rw [leftSplit, apartL.eq_bot, finrank_bot, add_zero] at leftDim
  rw [rightSplit, apartR.eq_bot, finrank_bot, add_zero] at rightDim
  change finrank F₂ G + 1 = finrank F₂ T at commonDim
  change finrank F₂ ↥(left.rows ⊔ right.rows) + finrank F₂ T = _ at combinedDim
  omega

/-- The earlier upper bound is optimal over all exact flat affine CNFs on the
    original witness space, including formulas with clauses of arbitrary width. -/
theorem conflicting_overlap_clause_lower (left right : RowSystem V)
    (disagrees : difference left right ≠ 0) (formula : List (Equations V))
    (correct : ∀ w, Admits formula w ↔ left.Accepts w ∨ right.Accepts w) :
    finrank F₂ ↥(left.rows ⊔ right.rows) ≤ formula.length + 1 := by
  let affineCNF := formula.map complement
  have proper (w : Dual F₂ V) :
      Satisfied affineCNF w ↔ left.Accepts w ∨ right.Accepts w :=
    (admits_iff_satisfied formula w).symm.trans (correct w)
  have bound := conflicting_overlap_cover_lower left right disagrees
    (AffineVolumeSAT.rejectionPieces affineCNF) (fun w =>
      (AffineVolumeSAT.rejects_cover_exact affineCNF w).trans (not_congr (proper w)))
  apply bound.trans
  apply Nat.add_le_add_right
  simpa only [affineCNF, List.length_map] using AffineVolumeSAT.rejection_size affineCNF

theorem conflicting_overlap_optimal (left right : RowSystem V) (disagrees : difference left right ≠ 0) :
    ∃ output : List (Equations V),
      output.length + 1 = finrank F₂ ↥(left.rows ⊔ right.rows) ∧
      (∀ c ∈ output, c.length ≤ 2) ∧
      (∀ w, Admits output w ↔ left.Accepts w ∨ right.Accepts w) ∧
      ∀ alternative : List (Equations V),
        (∀ w, Admits alternative w ↔ left.Accepts w ∨ right.Accepts w) →
        output.length ≤ alternative.length := by
  obtain ⟨out, size, widths, exactOut⟩ := conflicting_overlap_compress left right disagrees
  refine ⟨out, size, widths, exactOut, fun alternative equivalent => ?_⟩
  have bound := conflicting_overlap_clause_lower left right disagrees alternative equivalent
  omega

end AffineSelectorNormalization

#print axioms AffineSelectorNormalization.conflicting_overlap_cover_lower
#print axioms AffineSelectorNormalization.conflicting_overlap_optimal
