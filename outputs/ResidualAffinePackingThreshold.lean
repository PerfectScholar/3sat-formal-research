import ResidualAffineBinaryCoverCNF
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.AffineBinaryCover.PackingThreshold

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (bitEquiv bitEquiv_symm_false bitEquiv_symm_true)
open Turing.MultiTapeTM
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open ParityMajorityCover (BitField Vector Word)

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

abbrev Input := Equations × Nat
abbrev encInput := encPair XORSAT.encoding encNat
abbrev Slots (F : Equations) := ↥(XORSAT.labels F).toFinset

def Homogeneous (F : Equations) : Prop := ∀ e ∈ F, e.rhs = false

def atName (F : Equations) (v : Nat) : Vector (Slots F) →ₗ[BitField] BitField :=
  if h : v ∈ (XORSAT.labels F).toFinset then LinearMap.proj (⟨v,h⟩ : Slots F) else 0

def rowMap (F : Equations) (e : Eqn) : Vector (Slots F) →ₗ[BitField] BitField :=
  (e.vars.map (atName F)).sum

def direction (F : Equations) : Space (Slots F) :=
  ⨅ (e : Eqn) (_ : e ∈ F), (rowMap F e).ker

def Packing : Set Input := {q | Homogeneous q.1 ∧ ∃ s : Finset (Vector (Slots q.1)),
  Blocks s ∧ (∀ x ∈ s, x ∈ direction q.1) ∧ s.card = q.2}

def Scoped (F : Equations) (a : Nat → Bool) : Prop :=
  ∀ v, v ∉ XORSAT.labels F → a v = false

def Separate (a b : Nat → Bool) : Prop := ∀ v, ¬ (a v = true ∧ b v = true)

def Family (F : Equations) (k : Nat) : Prop :=
  ∃ f : Fin k → Nat → Bool,
    (∀ i, F.Holds (f i) ∧ Scoped F (f i) ∧ ∃ v, f i v = true) ∧
    ∀ i j, i ≠ j → Separate (f i) (f j)

def restrict (F : Equations) (a : Nat → Bool) : Vector (Slots F) :=
  readBits (fun v => a v.val)

def release (F : Equations) (x : Vector (Slots F)) (v : Nat) : Bool :=
  bitEquiv (atName F v x)

theorem release_inside {F : Equations} (x : Vector (Slots F)) {v : Nat} (inside : v ∈ XORSAT.labels F) :
    release F x v = bitEquiv (x ⟨v,List.mem_toFinset.mpr inside⟩) := by
  unfold release atName
  rw [dite_eq_left (List.mem_toFinset.mpr inside)]
  rfl

theorem release_scoped (F : Equations) (x : Vector (Slots F)) : Scoped F (release F x) := by
  intro v off
  unfold release atName
  rw [dite_eq_right (fun h => off (List.mem_toFinset.mp h)),LinearMap.zero_apply]
  rfl

theorem release_restrict {F : Equations} {a : Nat → Bool} (scope : Scoped F a) :
    release F (restrict F a) = a := by
  funext v
  by_cases h : v ∈ XORSAT.labels F
  · rw [release_inside _ h]
    exact bitEquiv.apply_symm_apply (a v)
  · exact (release_scoped F _ v h).trans (scope v h).symm

private theorem row_value (F : Equations) (e : Eqn) (x : Vector (Slots F)) :
    rowMap F e x = bitEquiv.symm ((e.vars.map (release F x)).sum) := by
  rw [map_list_sum]
  unfold rowMap
  induction e.vars with
  | nil => rfl
  | cons v tail ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,ih,release,bitEquiv.symm_apply_apply]

theorem direction_exact {F : Equations} (hom : Homogeneous F) (x : Vector (Slots F)) :
    x ∈ direction F ↔ F.Holds (release F x) := by
  simp only [direction,Submodule.mem_iInf,LinearMap.mem_ker,AffineSystem.Holds]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  rw [row_value,← bitEquiv_symm_false]
  change bitEquiv.symm _ = bitEquiv.symm false ↔ _ = e.rhs
  rw [hom e he,bitEquiv.symm.injective.eq_iff]

private theorem true_bit (b : BitField) : bitEquiv b = true ↔ b = 1 := by
  constructor
  · intro h
    exact bitEquiv.injective (h.trans (by decide : true = bitEquiv 1))
  · intro h
    subst b
    decide

private theorem zero_product {F : Equations} {a b : Nat → Bool} (h : Separate a b) :
    restrict F a * restrict F b = 0 := by
  funext i
  change bitEquiv.symm (a i.val) * bitEquiv.symm (b i.val) = 0
  have truth (x y : Bool) : ¬ (x = true ∧ y = true) →
      bitEquiv.symm x * bitEquiv.symm y = 0 := by
    cases x <;> cases y <;> decide
  exact truth _ _ (h i.val)

private theorem release_separate {F : Equations} {a b : Vector (Slots F)} (h : a*b=0) :
    Separate (release F a) (release F b) := by
  intro v hit
  by_cases inside : v ∈ XORSAT.labels F
  · let i : Slots F := ⟨v,List.mem_toFinset.mpr inside⟩
    have a1 : a i = 1 := (true_bit _).mp ((release_inside a inside).symm.trans hit.1)
    have b1 : b i = 1 := (true_bit _).mp ((release_inside b inside).symm.trans hit.2)
    have stop := congrFun h i
    change a i * b i = 0 at stop
    rw [a1,b1,one_mul] at stop
    exact one_ne_zero stop
  · exact Bool.false_ne_true ((release_scoped F a v inside).symm.trans hit.1)

theorem pack_exact {F : Equations} {k : Nat} (hom : Homogeneous F) :
    (F,k) ∈ Packing ↔ Family F k := by
  classical
  constructor
  · rintro ⟨_,s,blocks,inside,size⟩
    let pick : Fin k ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using size)).symm
    refine ⟨fun i => release F (pick i).val,?_,?_⟩
    · intro i
      have chosen := (pick i).property
      refine ⟨(direction_exact hom _).mp (inside _ chosen),release_scoped F _,?_⟩
      obtain ⟨v,hv⟩ : ∃ v : Slots F, (pick i).val v ≠ 0 := by
        by_contra! none
        exact blocks.1 _ chosen (funext none)
      have h1 := (AffinePivotDefect.bit_cases ((pick i).val v)).resolve_left hv
      exact ⟨v.val,(release_inside _ (List.mem_toFinset.mp v.property)).trans ((true_bit _).mpr h1)⟩
    · intro i j distinct
      have ne : (pick i).val ≠ (pick j).val := fun eq => distinct (pick.injective (Subtype.ext eq))
      exact release_separate (blocks.2 _ (pick i).property _ (pick j).property ne)
  · rintro ⟨f,hf,sep⟩
    let words := fun i => restrict F (f i)
    have nonzero (i : Fin k) : words i ≠ 0 := by
      obtain ⟨v,hv⟩ := (hf i).2.2
      have inside : v ∈ XORSAT.labels F :=
        not_not.mp fun h => Bool.false_ne_true (((hf i).2.1 v h).symm.trans hv)
      intro z
      have eq := congrFun z (⟨v,List.mem_toFinset.mpr inside⟩ : Slots F)
      change bitEquiv.symm (f i v) = 0 at eq
      rw [hv,bitEquiv_symm_true] at eq
      exact one_ne_zero eq
    have inj : Function.Injective words := by
      intro i j eq
      by_contra different
      have both := zero_product (F := F) (sep i j different)
      change words i * words j = 0 at both
      rw [← eq] at both
      apply nonzero i
      funext v
      have atV := congrFun both v
      change words i v * words i v = 0 at atV
      exact (mul_eq_zero.mp atV).elim id id
    let s := Finset.univ.image words
    refine ⟨hom,s,⟨?_,?_⟩,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact nonzero i
    · intro a ha b hb ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact zero_product (sep i j fun eq => ne (congrArg words eq))
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      apply (direction_exact hom _).mpr
      rw [show release F (words i) = f i from release_restrict (hf i).2.1]
      exact (hf i).1
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

end CanonicalResidual.AffineBinaryCover.PackingThreshold
