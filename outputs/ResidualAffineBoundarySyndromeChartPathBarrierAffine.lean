import ResidualAffineBoundarySyndromeChartPathBarrierPeriods

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)

local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1450000

def affineRead {width : Nat} (rows : Fin width → Eqn) (a : Assignment) : Fin width → Bool :=
  fun i => ((rows i).vars.map a).sum + (rows i).rhs

def AffineOwn {width : Nat} (rows : Fin width → Eqn) (P : Assignment → Prop) : Prop :=
  ∀ a b : Assignment, affineRead rows a = affineRead rows b → (P a ↔ P b)

theorem equal_read_is_period {w : Nat} {rows : Fin w → Eqn} {P : Assignment → Prop} (reads : AffineOwn rows P)
    {a b : Assignment} (same : affineRead rows a = affineRead rows b) : Period P (translate a b) := by
  let d := translate a b
  have zero (i : Fin w) : (((rows i).vars.map d).sum : Bool) = false := by
    have eq : (((rows i).vars.map a).sum : Bool) = ((rows i).vars.map b).sum :=
      add_right_cancel (congrFun same i)
    change (((rows i).vars.map fun v => a v + b v).sum : Bool) = false
    rw [List.sum_map_add,eq]
    cases (((rows i).vars.map b).sum : Bool) <;> rfl
  intro c
  apply reads
  funext i
  change (((rows i).vars.map c).sum : Bool) + (rows i).rhs =
    (((rows i).vars.map fun v => c v + d v).sum : Bool) + (rows i).rhs
  rw [List.sum_map_add,zero]
  change _ = _ + (0 : Bool) + _
  rw [add_zero]

theorem affine_width {m w : Nat} {S : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (proper : S ≠ sources m) (some : S.Nonempty) {rows : Fin w → Eqn}
    (reads : AffineOwn rows (Blocks m S)) : (affected S).card ≤ w := by
  let extend (u : ↥(affected S) → Bool) : Assignment :=
    fun j => if hj : j ∈ affected S then u ⟨j,hj⟩ else false
  let observation (u : ↥(affected S) → Bool) : Fin w → Bool := affineRead rows (extend u)
  have injective : Function.Injective observation := by
    intro a b same
    have stable := equal_read_is_period reads same
    have fixed := (exact_periods wide valid proper some _).mp stable
    funext j
    have zero : (a j ^^ b j) = false := by
      simpa [extend,FlipNormalization.xor,j.property] using fixed j j.property
    cases l : a j <;> cases r : b j <;> simp_all
  have size := Fintype.card_le_of_injective observation injective
  have powers : (2 : Nat)^(affected S).card ≤ 2^w := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] using size
  exact (Nat.pow_le_pow_iff_right (by decide)).mp powers

theorem proper_affine_width {m w : Nat} {S : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (proper : S ≠ sources m) (some : S.Nonempty) {rows : Fin w → Eqn}
    (reads : AffineOwn rows (Blocks m S)) : S.card+2 ≤ w :=
  (affected_card_lower valid some).trans (affine_width wide valid proper some reads)

inductive AffineBuild (m width arity : Nat) : Finset Nat → Prop
  | leaf (j : Nat) (used : j ∈ sources m) : AffineBuild m width arity {j}
  | fuse (parts : List (Finset Nat)) (rows : Fin width → Eqn)
      (children : ∀ S ∈ parts, AffineBuild m width arity S) (few : parts.length ≤ arity)
      (reads : AffineOwn rows (Blocks m (joinPieces parts))) :
      AffineBuild m width arity (joinPieces parts)

theorem affineBuild_to_named {m width arity : Nat} {S : Finset Nat} (wide : 3 ≤ m) (readable : 3 ≤ width)
    (made : AffineBuild m width arity S) : S ⊆ sources m ∧ Build m width arity S := by
  induction made with
  | leaf j used => exact ⟨Finset.singleton_subset_iff.mpr used,Build.leaf j used⟩
  | fuse parts rows children few reads ih =>
    have valid : joinPieces parts ⊆ sources m := by
      intro i hi
      obtain ⟨s,hs,member⟩ := mem_joinPieces.mp hi
      exact (ih s hs).1 member
    have build (names : Finset Nat) (bound : names.card ≤ width) (own : Own names (Blocks m (joinPieces parts))) :
        Build m width arity (joinPieces parts) :=
      Build.fuse parts names (fun s hs => (ih s hs).2) few bound own
    refine ⟨valid,?_⟩
    by_cases all : joinPieces parts = sources m
    · have own : Own {0} (Blocks m (joinPieces parts)) := all.symm ▸ singleton_observes_full wide
      exact build {0} (by simp; omega) own
    · by_cases live : (joinPieces parts).Nonempty
      · exact build (affected (joinPieces parts)) (affine_width wide valid all live reads)
          (affected_sufficient wide valid)
      · have none := Finset.not_nonempty_iff_eq_empty.mp live
        refine build ∅ (by simp) ?_
        intro a b _
        simp [Blocks,edges,none]

theorem full_affine_unbuildable {m width arity : Nat} (wide : 3 ≤ m) (readable : 3 ≤ width)
    (positive : 1 ≤ arity) (large : arity * (width-2) < m-2) :
    ¬ AffineBuild m width arity (sources m) := by
  intro made
  exact full_unbuildable wide readable positive large (affineBuild_to_named wide readable made).2

theorem every_fixed_affine_budget_has_obstruction {width arity : Nat}
    (readable : 3 ≤ width) (positive : 1 ≤ arity) :
    let m := arity*(width-2)+3
    AffineOwn (fun _ : Fin 1 => (⟨[0],false⟩ : Eqn)) (Blocks m (sources m)) ∧
      ¬ AffineBuild m width arity (sources m) := by
  dsimp only
  have w : 3 ≤ arity*(width-2)+3 := by omega
  refine ⟨?_,full_affine_unbuildable w readable positive (by omega)⟩
  intro a b same
  have guard : a 0 = b 0 := by
    have atZero := congrFun same (0 : Fin 1)
    simpa [affineRead,Bool.zero_eq_false] using atZero
  rw [full_blocks w,full_blocks w,guard]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
