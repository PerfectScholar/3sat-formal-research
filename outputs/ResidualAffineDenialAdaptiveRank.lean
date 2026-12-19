import ResidualAffineDenialAdaptiveControls
import AffineCommonSliceRank

/-! The address experiment still requires rank seven if a fixed observation is
allowed to read arbitrary affine forms instead of named coordinates. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffinePivotDefect AffineScopeJoin AffineIntersectionRank AffineCommonSliceRank Module

abbrev Space := Fin 7 → F₂

noncomputable def direction (n : Nat) : Space :=
  if h : n < 7 then (Pi.basisFun F₂ (Fin 7)) ⟨n,h⟩ else 0

noncomputable def read (x : Witness Space) (n : Nat) : Bool := decide (x (direction n) = 1)

noncomputable def realize (a : Assignment) : Witness Space :=
  (Pi.basisFun F₂ (Fin 7)).constr F₂ (fun i => if a i.val then 1 else 0)

theorem realize_reads (a : Assignment) (n : Nat) (small : n < 7) : read (realize a) n = a n := by
  rw [read,direction,dite_eq_left small,realize,Basis.constr_basis]
  cases a n <;> decide

private theorem same_bit {x y : F₂} (same : decide (x = 1) = decide (y = 1)) : x = y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> simp_all

private theorem false_literal {c : Row} {l : Literal Nat} {a : Assignment}
    (seen : l ∈ c) (denied : c.eval a = false) : a l.1 = !l.2 := by
  apply (AffineClauseVolume.literal_false l a).mp
  apply Bool.eq_false_iff.mpr
  intro h
  have yes := (Clause.eval_eq_true_iff a c).mpr ⟨l,seen,(Literal.eval_eq_true_iff ..).mp h⟩
  exact Bool.false_ne_true (denied.symm.trans yes)

def CommonAffine (U : Submodule F₂ Space) : Prop :=
  ∀ x : Witness Space, ∃ c ∈ rows false, ∀ y : Witness Space,
    y.comp U.subtype = x.comp U.subtype → c.eval (read y) = false

private theorem realized_denied (i : Fin 7) (a b c : Bool)
    (denied : (leaf false a b c).eval (read (realize (before i))) = false) :
    (leaf false a b c).eval (before i) = false := by
  have root : (0 : Nat) < 7 := by decide
  have child : second a < 7 := by cases a <;> decide
  have grandchild : third a b < 7 := by cases a <;> cases b <;> decide
  rw [eval_leaf] at denied ⊢
  simpa only [realize_reads (before i) 0 root,realize_reads (before i) _ child,
    realize_reads (before i) _ grandchild] using denied

theorem common_affine_sees_basis {U : Submodule F₂ Space} (common : CommonAffine U) (i : Fin 7) :
    (Pi.basisFun F₂ (Fin 7)) i ∈ U := by
  let x := realize (before i)
  obtain ⟨r,used,fiber⟩ := common x
  obtain ⟨a,b,c,rfl⟩ := leaf_of_mem used
  obtain ⟨l,seen,name⟩ := denied_reads i a b c (realized_denied i a b c (fiber x rfl))
  let S := F₂ ∙ (Pi.basisFun F₂ (Fin 7)) i
  have one (y : Witness Space) (same : y.comp U.subtype = x.comp U.subtype) :
      y ((Pi.basisFun F₂ (Fin 7)) i) = x ((Pi.basisFun F₂ (Fin 7)) i) := by
    have eq : read y l.1 = read x l.1 := (false_literal seen (fiber y same)).trans
      (false_literal seen (fiber x rfl)).symm
    rw [name] at eq
    simpa [read,direction,i.isLt] using (same_bit (x := y (direction i.val)) (y := x (direction i.val)) eq)
  have witnessed : FiberDenial U S (x.comp S.subtype) x := by
    intro y same
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change y (k • (Pi.basisFun F₂ (Fin 7)) i) = x (k • (Pi.basisFun F₂ (Fin 7)) i)
    rw [map_smul,map_smul,one y same]
  have inclusion := ((fiber_denial_exact U S (x.comp S.subtype) x).mp witnessed).1
  exact inclusion (Submodule.subset_span (Set.mem_singleton _))

theorem common_affine_full_rank {U : Submodule F₂ Space} (common : CommonAffine U) : finrank F₂ U = 7 := by
  let basis := Pi.basisFun F₂ (Fin 7)
  have includes : Submodule.span F₂ (Set.range basis) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact common_affine_sees_basis common i
  rw [basis.span_eq] at includes
  have top : U = ⊤ := top_le_iff.mp includes
  rw [top,finrank_top,Module.finrank_eq_card_basis basis,Fintype.card_fin]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Controls.common_affine_full_rank
