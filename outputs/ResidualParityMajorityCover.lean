import BoundaryStates
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finiteness

/-! A majority-closed part of a parity slice contains at most half as many independent bits. -/
namespace CanonicalResidual.ParityMajorityCover

open BoundaryStates (MajorityClosed majority)
open Cslib.BitString (bitEquiv)
open Matrix Module
open scoped BigOperators

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

abbrev BitField := ZMod 2
abbrev Word (ι : Type) := ι → Bool
abbrev Vector (ι : Type) := ι → BitField

def tally {ι : Type} [Fintype ι] (a : Word ι) : BitField :=
  ∑ i, bitEquiv.symm (a i)

private def translate {ι : Type} (a t : Word ι) : Vector ι :=
  fun i => bitEquiv.symm (a i) + bitEquiv.symm (t i)

private theorem translate_inj {ι : Type} (t : Word ι) : Function.Injective (translate · t) := by
  intro a b eq
  funext i
  exact bitEquiv.symm.injective (add_right_cancel (congrFun eq i))

private abbrev pairing (ι : Type) [Fintype ι] : LinearMap.BilinForm BitField (Vector ι) :=
  dotProductBilin BitField BitField

private theorem pairing_nondegenerate (ι : Type) [Fintype ι] :
    (pairing ι).Nondegenerate :=
  ⟨fun x hx => dotProduct_eq_zero x hx,
    fun y hy => dotProduct_eq_zero y fun x => by rw [dotProduct_comm]; exact hy x⟩

private theorem pair_truth (a b t : Bool) :
    (bitEquiv.symm a + bitEquiv.symm t) * (bitEquiv.symm b + bitEquiv.symm t) =
      bitEquiv.symm (majority a b t) + bitEquiv.symm t := by
  cases a <;> cases b <;> cases t <;> decide

private theorem bit_add_self (x : BitField) : x + x = 0 :=
  (show ∀ z : BitField, z + z = 0 by decide) x

private theorem orthogonal_translate {ι : Type} [Fintype ι] {part : Finset (Word ι)}
    {b : BitField} (whole : ∀ a ∈ part, tally a = b)
    (closed : MajorityClosed (· ∈ part)) {a c t : Word ι}
    (ha : a ∈ part) (hc : c ∈ part) (ht : t ∈ part) :
    pairing ι (translate a t) (translate c t) = 0 := by
  change (∑ i, translate a t i * translate c t i) = 0
  simp only [translate,pair_truth,Finset.sum_add_distrib]
  change tally (fun i => majority (a i) (c i) (t i)) + tally t = 0
  rw [whole _ (closed a c t ha hc ht),whole t ht,bit_add_self]

/-- This upper bound requires majority closure alone, not closure under affine combinations. -/
theorem part_card_le {ι : Type} [Fintype ι] (part : Finset (Word ι)) (b : BitField)
    (whole : ∀ a ∈ part, tally a = b) (closed : MajorityClosed (· ∈ part)) :
    part.card ≤ 2 ^ (Fintype.card ι / 2) := by
  classical
  by_cases occupied : part.Nonempty
  · obtain ⟨t,ht⟩ := occupied
    let points := part.image (translate · t)
    let S : Submodule BitField (Vector ι) := Submodule.span BitField (points : Set (Vector ι))
    have vanishes (a c : Vector ι) (ha : a ∈ points) (hc : c ∈ points) : pairing ι a c = 0 := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
      exact orthogonal_translate whole closed hx hy ht
    have inOrth : S ≤ (pairing ι).orthogonal S := by
      apply Submodule.span_le.mpr
      intro a ha
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro c hc
      let test : Vector ι →ₗ[BitField] BitField := (pairing ι).flip a
      have zero : S ≤ LinearMap.ker test := Submodule.span_le.mpr fun y hy =>
        LinearMap.mem_ker.mpr (vanishes y a hy ha)
      exact LinearMap.mem_ker.mp (zero hc)
    have bound := Submodule.finrank_mono inOrth
    rw [LinearMap.BilinForm.finrank_orthogonal (pairing_nondegenerate ι),Module.finrank_fintype_fun_eq_card] at bound
    have dim : finrank BitField S ≤ Fintype.card ι / 2 := by omega
    let : Fintype S := Fintype.ofFinite S
    let embed : (↥points) → S := fun v => ⟨v.1,Submodule.subset_span v.2⟩
    have card := Fintype.card_le_of_injective embed (fun x y h =>
      Subtype.ext (congrArg (fun w : S => w.val) h))
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := BitField),ZMod.card] at card
    have translation : points.card = part.card :=
      Finset.card_image_of_injective part (translate_inj t)
    rw [translation] at card
    exact card.trans (Nat.pow_le_pow_right (by decide) dim)
  · simp [Finset.not_nonempty_iff_eq_empty.mp occupied]

noncomputable def piece {ι : Type} [Fintype ι] (P : Word ι → Prop) : Finset (Word ι) := by
  classical
  exact Finset.univ.filter P

@[simp] theorem mem_piece {ι : Type} [Fintype ι] (P : Word ι → Prop) (a : Word ι) :
    a ∈ piece P ↔ P a := by
  classical
  simp [piece]

theorem cover_size {ι I : Type} [Fintype ι] [Fintype I] (target : Finset (Word ι))
    (branches : I → Word ι → Prop) (b : BitField)
    (contained : ∀ i a, branches i a → tally a = b)
    (cover : ∀ a ∈ target, ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) :
    target.card ≤ Fintype.card I * 2 ^ (Fintype.card ι / 2) := by
  classical
  let parts := fun i => piece (branches i)
  have sub : target ⊆ Finset.univ.biUnion parts := by
    intro a ha
    obtain ⟨i,hi⟩ := cover a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,(mem_piece _ _).mpr hi⟩
  calc
    _ ≤ (Finset.univ.biUnion parts).card := Finset.card_le_card sub
    _ ≤ _ := by
      rw [← Finset.card_univ]
      apply Finset.card_biUnion_le_card_mul
      intro i _
      apply part_card_le (parts i) b (fun a ha => contained i a ((mem_piece _ _).mp ha))
      intro a c d ha hc hd
      exact (mem_piece _ _).mpr (closed i a c d
        ((mem_piece _ _).mp ha) ((mem_piece _ _).mp hc) ((mem_piece _ _).mp hd))

theorem tally_option {ι : Type} [Fintype ι] (a : Word (Option ι)) :
    tally a = bitEquiv.symm (a none) + tally (fun i => a (some i)) := by
  unfold tally
  exact Fintype.sum_option _

/-- Picking the remaining bits determines a unique parity bit. -/
def sliceEquiv (ι : Type) [Fintype ι] (b : BitField) :
    {a : Word (Option ι) // tally a = b} ≃ Word ι where
  toFun a := fun i => a.1 (some i)
  invFun a := ⟨fun i => i.elim (bitEquiv (b - tally a)) a,by
    rw [tally_option]
    change bitEquiv.symm (bitEquiv (b - tally a)) + tally a = b
    rw [bitEquiv.symm_apply_apply,sub_add_cancel]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    cases i with
    | some j => rfl
    | none =>
      have read : bitEquiv.symm (a.1 none) + tally (fun i => a.1 (some i)) = b := by
        rw [← tally_option,a.2]
      change bitEquiv (b - tally (fun i => a.1 (some i))) = a.1 none
      have first : b - tally (fun i => a.1 (some i)) = bitEquiv.symm (a.1 none) :=
        (sub_eq_iff_eq_add.mpr read.symm)
      rw [first,bitEquiv.apply_symm_apply]
  right_inv := fun _ => rfl

theorem slice_card (ι : Type) [Fintype ι] (b : BitField) :
    (piece (fun a : Word (Option ι) => tally a = b)).card = 2 ^ Fintype.card ι := by
  classical
  let equiv : ↥(piece (fun a : Word (Option ι) => tally a = b)) ≃ Word ι :=
    (Equiv.subtypeEquivRight (fun a => mem_piece _ a)).trans (sliceEquiv ι b)
  have card := Fintype.card_congr equiv
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using card

theorem parity_cover_lower {ι I : Type} [Fintype ι] [Fintype I] (branches : I → Word (Option ι) → Prop)
    (b : BitField) (sound : ∀ i a, branches i a → tally a = b)
    (cover : ∀ a, tally a = b → ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) :
    2 ^ (Fintype.card ι / 2) ≤ Fintype.card I := by
  have bound := cover_size (piece (fun a : Word (Option ι) => tally a = b))
    branches b sound (fun a h => cover a ((mem_piece _ _).mp h)) closed
  rw [slice_card,Fintype.card_option] at bound
  have split : Fintype.card ι = Fintype.card ι / 2 + (Fintype.card ι + 1) / 2 := by omega
  conv at bound => lhs; rw [split,pow_add]
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

theorem parity_bit_depth_lower {ι : Type} [Fintype ι] (k : Nat)
    (branches : Word (Fin k) → Word (Option ι) → Prop) (b : BitField)
    (sound : ∀ i a, branches i a → tally a = b)
    (cover : ∀ a, tally a = b → ∃ i, branches i a)
    (closed : ∀ i, MajorityClosed (branches i)) : Fintype.card ι / 2 ≤ k := by
  have h := parity_cover_lower branches b sound cover closed
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp h

end CanonicalResidual.ParityMajorityCover
