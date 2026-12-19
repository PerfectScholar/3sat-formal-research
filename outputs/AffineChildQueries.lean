import AffineOverlapProjection

/-! Each mixed case induces a single deterministic boundary query on each child. -/

namespace AffineChildQueries

open AffineScopeJoin AffinePivotDefect AffineRelationContraction
  AffineMixedProjection AffineOverlapProjection Module

variable {W X : Type} [AddCommGroup W] [Module F₂ W] [AddCommGroup X] [Module F₂ X]

theorem no_overlap {A D M : Submodule F₂ W} (separate : Disjoint A D)
    (complement : IsCompl (A ⊔ D) M) :
    Disjoint (A ⊔ M) D := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, ha, m, hm, total⟩ := Submodule.mem_sup.mp hx.1
  have inPure : m ∈ A ⊔ D := by
    rw [show m = x - a by rw [← total, add_comm a m, add_sub_cancel_right]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx.2) (Submodule.mem_sup_left ha)
  have mZero := Submodule.disjoint_def.mp complement.disjoint m inPure hm
  have same : a = x := by simpa [mZero] using total
  exact (Submodule.mem_bot (R := F₂)).mpr (Submodule.disjoint_def.mp separate x (same ▸ ha) hx.2)

private theorem inspect_sup {A M : Submodule F₂ W} (p : W →ₗ[F₂] X)
    (side : Disjoint (A ⊔ M) (LinearMap.ker p))
    (covers : (A ⊔ M) ⊔ LinearMap.ker p = ⊤) :
    Function.Bijective (p.rangeRestrict.comp (A ⊔ M : Submodule F₂ W).subtype) := by
  constructor
  · intro x y equal
    have images : p x.val = p y.val :=
      congrArg (fun v : LinearMap.range p => v.val) equal
    have killed : (x - y).val ∈ LinearMap.ker p := by
      apply LinearMap.mem_ker.mpr
      change p (x.val - y.val) = 0
      rw [map_sub, images, sub_self]
    have zero := Submodule.disjoint_def.mp side _ (x - y).property killed
    exact sub_eq_zero.mp (Subtype.ext zero)
  · rintro ⟨y, x, rfl⟩
    have all : x ∈ (A ⊔ M) ⊔ LinearMap.ker p := by rw [covers]; trivial
    obtain ⟨a, ha, d, hd, sum⟩ := Submodule.mem_sup.mp all
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    change p a = p x
    rw [← sum, map_add, LinearMap.mem_ker.mp hd, add_zero]

/-- Standard coordinates on the query range are a change of basis of the pure
    and mixed coordinates of the same side. -/
theorem child_query (p : W →ₗ[F₂] X) {A M : Submodule F₂ W}
    (separate : Disjoint A M)
    (side : Disjoint (A ⊔ M) (LinearMap.ker p))
    (covers : (A ⊔ M) ⊔ LinearMap.ker p = ⊤)
    (pureValues : Section A) (mixedValues : Section M) :
    ∃ sig : Section (LinearMap.range p), ∀ f : Witness X,
      ((f.comp p).comp A.subtype = pureValues ∧ (f.comp p).comp M.subtype = mixedValues) ↔
        f.comp (LinearMap.range p).subtype = sig := by
  have agree : restrict (A := A ⊓ M) inf_le_left pureValues = restrict inf_le_right mixedValues := by
    apply LinearMap.ext
    intro x
    have zero : x = 0 := Subtype.ext (Submodule.disjoint_def.mp separate x.val x.property.1 x.property.2)
    rw [zero, map_zero, map_zero]
  obtain ⟨w, wPure, wMixed⟩ := glue pureValues mixedValues agree
  let morph := p.rangeRestrict.comp (A ⊔ M : Submodule F₂ W).subtype
  let equiv := LinearEquiv.ofBijective morph (inspect_sup p side covers)
  let sig := w.comp equiv.symm.toLinearMap
  refine ⟨sig, fun f => ?_⟩
  let onSum := (f.comp p).comp (A ⊔ M : Submodule F₂ W).subtype
  have localExact :
      ((f.comp p).comp A.subtype = pureValues ∧ (f.comp p).comp M.subtype = mixedValues) ↔
        onSum = w := by
    constructor
    · rintro ⟨eqA, eqM⟩
      apply sections_equal_on_sup
      · exact eqA.trans wPure.symm
      · exact eqM.trans wMixed.symm
    · intro eq
      exact ⟨(congrArg (restrict (A := A) le_sup_left) eq).trans wPure,
        (congrArg (restrict (A := M) le_sup_right) eq).trans wMixed⟩
  rw [localExact]
  constructor
  · intro fits
    apply LinearMap.ext
    intro x
    have eq := LinearMap.congr_fun fits (equiv.symm x)
    have body : morph (equiv.symm x) = x := equiv.apply_symm_apply x
    change f (morph (equiv.symm x)).val = sig x at eq
    rwa [body] at eq
  · intro fits
    apply LinearMap.ext
    intro x
    have eq := LinearMap.congr_fun fits (equiv x)
    change onSum x = w (equiv.symm (equiv x)) at eq
    rwa [equiv.symm_apply_apply] at eq

theorem child_query_of_complement (p : W →ₗ[F₂] X) {A M : Submodule F₂ W}
    (pureSep : Disjoint A (LinearMap.ker p))
    (complement : IsCompl (A ⊔ LinearMap.ker p) M)
    (pureValues : Section A) (mixedValues : Section M) :
    ∃ sig : Section (LinearMap.range p), ∀ f : Witness X,
      ((f.comp p).comp A.subtype = pureValues ∧ (f.comp p).comp M.subtype = mixedValues) ↔
        f.comp (LinearMap.range p).subtype = sig := by
  refine child_query p ?_ (no_overlap pureSep complement) ?_ pureValues mixedValues
  · exact complement.disjoint.mono_left le_sup_left
  · rw [sup_right_comm, complement.sup_eq_top]

section Overlap

variable {V : Type} [AddCommGroup V] [Module F₂ V] {L R : Submodule F₂ V}

def accepted {Y : Type} [AddCommGroup Y] [Module F₂ Y] {B : Submodule F₂ Y}
    (good : Witness Y → Prop) (sig : Section B) : Prop :=
  ∃ f, good f ∧ f.comp B.subtype = sig

theorem fixed_child_queries (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    {M : Submodule F₂ (pull B)} (complement : IsCompl (pure (pull B)) M)
    (sig : Section B) (key : Section M) :
    let target := sig.comp (toBoundary B)
    ∃ left : Section (childLeft B), ∃ right : Section (childRight B),
      (∀ goodL : Section L → Prop,
        leftTest M goodL (target.comp (pureLeft (pull B)).subtype) key ↔ accepted goodL left) ∧
      (∀ goodR : Section R → Prop,
        rightTest M goodR (target.comp (pureRight (pull B) ⊔ M).subtype) key ↔
          accepted goodR right) := by
  intro target
  let p := (LinearMap.fst F₂ L R).comp (pull B).subtype
  let q := (LinearMap.snd F₂ L R).comp (pull B).subtype
  have leftSep : Disjoint (pureLeft (pull B)) (LinearMap.ker p) := pure_disjoint (pull B)
  have rightSep : Disjoint (pureRight (pull B)) (LinearMap.ker q) := (pure_disjoint (pull B)).symm
  have rightCompl : IsCompl (pureRight (pull B) ⊔ LinearMap.ker q) M := by
    change IsCompl (pureRight (pull B) ⊔ pureLeft (pull B)) M
    rw [sup_comm]
    exact complement
  obtain ⟨a, aExact⟩ := child_query_of_complement p leftSep complement
    (target.comp (pureLeft (pull B)).subtype) key
  obtain ⟨b, bExact⟩ := child_query_of_complement q rightSep rightCompl
    (target.comp (pureRight (pull B)).subtype) (target.comp M.subtype - key)
  refine ⟨a, b, ?_, ?_⟩
  · intro good
    constructor
    · rintro ⟨f, holds, pureRead, mixedRead⟩
      exact ⟨f, holds, (aExact f).mp ⟨pureRead, mixedRead⟩⟩
    · rintro ⟨f, holds, atChild⟩
      obtain ⟨pureRead, mixedRead⟩ := (aExact f).mpr atChild
      exact ⟨f, holds, pureRead, mixedRead⟩
  · intro good
    constructor
    · rintro ⟨g, holds, pureRead, mixedRead⟩
      exact ⟨g, holds, (bExact g).mp ⟨pureRead, mixedRead⟩⟩
    · rintro ⟨g, holds, atChild⟩
      obtain ⟨pureRead, mixedRead⟩ := (bExact g).mpr atChild
      exact ⟨g, holds, pureRead, mixedRead⟩

theorem queries_exact (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    {M : Submodule F₂ (pull B)} (complement : IsCompl (pure (pull B)) M) (sig : Section B) :
    ∃ left : Section M → Section (childLeft B), ∃ right : Section M → Section (childRight B),
      ∀ (goodL : Section L → Prop) (goodR : Section R → Prop),
        (∃ h : Section (L ⊔ R), goodL (restrict le_sup_left h) ∧
          goodR (restrict le_sup_right h) ∧ h.comp B.subtype = sig) ↔
          ∃ key, accepted goodL (left key) ∧ accepted goodR (right key) := by
  classical
  have each := fixed_child_queries B complement sig
  choose left right fits using each
  refine ⟨left, right, fun goodL goodR => ?_⟩
  exact (overlap_cases_exact B complement goodL goodR sig).trans
    (exists_congr (fun key => and_congr ((fits key).1 goodL) ((fits key).2 goodR)))

end Overlap

end AffineChildQueries

#print axioms AffineChildQueries.child_query
#print axioms AffineChildQueries.fixed_child_queries
#print axioms AffineChildQueries.queries_exact
