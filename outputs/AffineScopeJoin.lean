import AffineBatchProjection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-! Exact boundary information for the union of two affine clause scopes. -/

namespace AffineScopeJoin

open AffinePivotDefect Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Section (S : Submodule F₂ V) := S →ₗ[F₂] F₂

def restrict {A B : Submodule F₂ V} (h : A ≤ B) (f : Section B) : Section A :=
  f.comp (Submodule.inclusion h)

theorem restrict_chain {A B C : Submodule F₂ V} (ab : A ≤ B) (bc : B ≤ C)
    (f : Section C) : restrict ab (restrict bc f) = restrict (ab.trans bc) f := by
  ext x
  rfl

private def sumMap (L R : Submodule F₂ V) : L × R →ₗ[F₂] (L ⊔ R : Submodule F₂ V) :=
  (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)

private theorem sumMap_surjective (L R : Submodule F₂ V) :
    Function.Surjective (sumMap L R) := by
  intro x
  obtain ⟨l, hl, r, hr, eq⟩ := Submodule.mem_sup.mp x.property
  exact ⟨(⟨l, hl⟩, ⟨r, hr⟩), Subtype.ext eq⟩

theorem glue {L R : Submodule F₂ V} (f : Section L) (g : Section R)
    (agree : restrict (A := L ⊓ R) inf_le_left f = restrict inf_le_right g) :
    ∃ h : Section (L ⊔ R), restrict le_sup_left h = f ∧ restrict le_sup_right h = g := by
  let addition := sumMap L R
  have factor : LinearMap.ker addition ≤ LinearMap.ker (f.coprod g) := by
    intro x hx
    rcases x with ⟨l, r⟩
    have zero : l.val + r.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have equal : l.val = r.val :=
      add_right_cancel (zero.trans (AffineBatchProjection.add_self_zero r.val).symm)
    have lInR : l.val ∈ R := equal ▸ r.property
    have same := LinearMap.congr_fun agree ⟨l.val, l.property, lInR⟩
    have sameValues : f l = g r := by
      change f l = g ⟨l.val, lInR⟩ at same
      rw [same, show (⟨l.val, lInR⟩ : R) = r from Subtype.ext equal]
    apply LinearMap.mem_ker.mpr
    change f l + g r = 0
    rw [sameValues, AffineBatchProjection.add_self_zero]
  let equiv := addition.quotKerEquivOfSurjective (sumMap_surjective L R)
  let extension := (LinearMap.ker addition).liftQ (f.coprod g) factor
  let h : Section (L ⊔ R) := extension.comp equiv.symm.toLinearMap
  have evaluate (x : L × R) : h (addition x) = (f.coprod g) x := by
    change extension (equiv.symm (addition x)) = (f.coprod g) x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨h, ?_, ?_⟩
  · ext x
    simpa [restrict, addition, sumMap] using evaluate (x, 0)
  · ext x
    simpa [restrict, addition, sumMap] using evaluate (0, x)

theorem sections_equal_on_sup {L R : Submodule F₂ V} {f g : Section (L ⊔ R)}
    (left : restrict le_sup_left f = restrict le_sup_left g)
    (right : restrict le_sup_right f = restrict le_sup_right g) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨l, hl, r, hr, equal⟩ := Submodule.mem_sup.mp x.property
  let l' : (L ⊔ R : Submodule F₂ V) := ⟨l, Submodule.mem_sup_left hl⟩
  let r' : (L ⊔ R : Submodule F₂ V) := ⟨r, Submodule.mem_sup_right hr⟩
  have leftValue : f l' = g l' := LinearMap.congr_fun left ⟨l, hl⟩
  have rightValue : f r' = g r' := LinearMap.congr_fun right ⟨r, hr⟩
  rw [← show l' + r' = x from Subtype.ext equal, map_add, map_add, leftValue, rightValue]

abbrev Boundary (S O : Submodule F₂ V) : Submodule F₂ V := S ⊓ O

abbrev LeftBoundary (L R O : Submodule F₂ V) := Boundary L (R ⊔ O)

abbrev RightBoundary (L R O : Submodule F₂ V) := Boundary R (L ⊔ O)

abbrev JoinScope (L R O : Submodule F₂ V) := LeftBoundary L R O ⊔ RightBoundary L R O

theorem child_overlap (L R O : Submodule F₂ V) :
    LeftBoundary L R O ⊓ RightBoundary L R O = L ⊓ R := by
  apply le_antisymm
  · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_left))

theorem join_le_parent (L R O : Submodule F₂ V) : JoinScope L R O ≤ L ⊔ R :=
  sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)

theorem boundary_le_join (L R O : Submodule F₂ V) :
    Boundary (L ⊔ R) O ≤ JoinScope L R O := by
  intro x hx
  obtain ⟨l, hl, r, hr, eq⟩ := Submodule.mem_sup.mp hx.1
  have lOut : l ∈ R ⊔ O := by
    rw [show l = x - r by rw [← eq, add_sub_cancel_right]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx.2) (Submodule.mem_sup_left hr)
  have rOut : r ∈ L ⊔ O := by
    rw [show r = x - l by rw [← eq, add_comm l r, add_sub_cancel_right]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx.2) (Submodule.mem_sup_left hl)
  exact Submodule.mem_sup.mpr ⟨l, ⟨hl, lOut⟩, r, ⟨hr, rOut⟩, eq⟩

def Trace {S B : Submodule F₂ V} (h : B ≤ S) (good : Section S → Prop)
    (sig : Section B) : Prop :=
  ∃ f : Section S, good f ∧ restrict h f = sig

theorem join_exact (L R O : Submodule F₂ V)
    (goodL : Section L → Prop) (goodR : Section R → Prop)
    (sig : Section (Boundary (L ⊔ R) O)) :
    Trace inf_le_left (fun f => goodL (restrict le_sup_left f) ∧ goodR (restrict le_sup_right f))
        sig ↔
      ∃ j : Section (JoinScope L R O),
        restrict (boundary_le_join L R O) j = sig ∧
        Trace (B := LeftBoundary L R O) inf_le_left goodL (restrict le_sup_left j) ∧
        Trace (B := RightBoundary L R O) inf_le_left goodR (restrict le_sup_right j) := by
  constructor
  · rintro ⟨f, ⟨leftOk, rightOk⟩, atBoundary⟩
    let j := restrict (join_le_parent L R O) f
    refine ⟨j, ?_, ⟨_, leftOk, ?_⟩, ⟨_, rightOk, ?_⟩⟩
    · rwa [show restrict (boundary_le_join L R O) j = restrict inf_le_left f from
        restrict_chain _ _ _]
    · rw [restrict_chain, show restrict le_sup_left j = _ from restrict_chain _ _ _]
    · rw [restrict_chain, show restrict le_sup_right j = _ from restrict_chain _ _ _]
  · rintro ⟨j, parentValue, ⟨f, leftOk, leftValue⟩, ⟨g, rightOk, rightValue⟩⟩
    let dLeft : L ⊓ R ≤ LeftBoundary L R O := le_inf inf_le_left (inf_le_right.trans le_sup_left)
    let dRight : L ⊓ R ≤ RightBoundary L R O := le_inf inf_le_right (inf_le_left.trans le_sup_left)
    have agree : restrict (A := L ⊓ R) inf_le_left f = restrict inf_le_right g := calc
      _ = restrict dLeft (restrict inf_le_left f) := (restrict_chain _ _ _).symm
      _ = restrict dLeft (restrict le_sup_left j) := congrArg (restrict dLeft) leftValue
      _ = restrict dRight (restrict le_sup_right j) := by rw [restrict_chain, restrict_chain]
      _ = restrict dRight (restrict inf_le_left g) := congrArg (restrict dRight) rightValue.symm
      _ = _ := restrict_chain _ _ _
    obtain ⟨h, glueLeft, glueRight⟩ := glue f g agree
    have hJoin : restrict (join_le_parent L R O) h = j := by
      apply sections_equal_on_sup
      · calc
          _ = restrict inf_le_left (restrict le_sup_left h) := by
            rw [restrict_chain, restrict_chain]
          _ = restrict inf_le_left f := congrArg (restrict inf_le_left) glueLeft
          _ = _ := leftValue
      · calc
          _ = restrict inf_le_left (restrict le_sup_right h) := by
            rw [restrict_chain, restrict_chain]
          _ = restrict inf_le_left g := congrArg (restrict inf_le_left) glueRight
          _ = _ := rightValue
    refine ⟨h, ⟨glueLeft.symm ▸ leftOk, glueRight.symm ▸ rightOk⟩, ?_⟩
    calc
      _ = restrict (boundary_le_join L R O) (restrict (join_le_parent L R O) h) :=
        (restrict_chain _ _ _).symm
      _ = restrict (boundary_le_join L R O) j := congrArg _ hJoin
      _ = sig := parentValue

theorem join_rank [FiniteDimensional F₂ V] (L R O : Submodule F₂ V) :
    finrank F₂ (JoinScope L R O) + finrank F₂ (L ⊓ R : Submodule F₂ V) =
      finrank F₂ (LeftBoundary L R O) + finrank F₂ (RightBoundary L R O) := by
  have balance := Submodule.finrank_sup_add_finrank_inf_eq (LeftBoundary L R O) (RightBoundary L R O)
  rwa [child_overlap] at balance

end AffineScopeJoin

#print axioms AffineScopeJoin.join_exact
#print axioms AffineScopeJoin.join_rank
