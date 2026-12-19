import ResidualJointBoundaryMajority
import Mathlib.Data.Fintype.BigOperators

/-! The simultaneous choices missed by any small collection of auxiliary phases. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL BoundaryStates
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Picks (blocks : I → Finset Nat) := ∀ i, ↥(blocks i)

def gridAssign {blocks : I → Finset Nat} (sign : Nat → Bool) (p : Picks blocks) (v : Nat) : Bool :=
  if ∃ i, (p i).val = v then sign v else !(sign v)

omit [DecidableEq I] in
private theorem grid_holds {blocks : I → Finset Nat} (sign : Nat → Bool) (p : Picks blocks) :
    Holds blocks sign (gridAssign sign p) := by
  intro i
  have hit : ∃ j, (p j).val = (p i).val := ⟨i,rfl⟩
  exact ⟨(p i).val,(p i).property,by simp [gridAssign,hit]⟩

private theorem grid_miss {blocks : I → Finset Nat} (sign : Nat → Bool)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (p : Picks blocks) {i : I} (v : ↥(blocks i)) (different : p i ≠ v) :
    gridAssign sign p v.val = !(sign v.val) := by
  have miss : ¬ ∃ j, (p j).val = v.val := by
    rintro ⟨j,equal⟩
    have ji : j = i := by
      by_contra distinct
      exact Finset.disjoint_left.mp (apart distinct)
        (equal ▸ (p j).property) v.property
    subst j
    exact different (Subtype.ext equal)
  simp [gridAssign,miss]

noncomputable def phaseChoices (f : CNF Nat) (aux : Finset Nat) (blocks : I → Finset Nat)
    (sign : Nat → Bool) (q : Phase aux) : Finset (Picks blocks) := by
  classical
  exact Finset.univ.filter fun p => ∃ b,
    (∀ v ∉ aux, b v = gridAssign sign p v) ∧ InPhase f aux q b

private theorem mem_phaseChoices {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} {q : Phase aux} {p : Picks blocks} :
    p ∈ phaseChoices f aux blocks sign q ↔
      ∃ b, (∀ v ∉ aux, b v = gridAssign sign p v) ∧ InPhase f aux q b := by
  classical
  simp [phaseChoices]

theorem phaseChoices_coordinate {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (q : Phase aux) (i : I) :
    ((phaseChoices f aux blocks sign q).image fun p => p i).card ≤ 2 := by
  classical
  by_contra! largeImage
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp largeImage
  obtain ⟨p,hp,px⟩ := Finset.mem_image.mp hx
  obtain ⟨r,hr,ry⟩ := Finset.mem_image.mp hy
  obtain ⟨s,hs,sz⟩ := Finset.mem_image.mp hz
  obtain ⟨a,agreesA,okA⟩ := mem_phaseChoices.mp hp
  obtain ⟨b,agreesB,okB⟩ := mem_phaseChoices.mp hr
  obtain ⟨c,agreesC,okC⟩ := mem_phaseChoices.mp hs
  let m (v : Nat) := majority (a v) (b v) (c v)
  have valid : InPhase f aux q m := phase_majority exact large width q a b c okA okB okC
  obtain ⟨v,inBlock,selected⟩ := (exact m).mp ⟨m,fun _ _ => rfl,valid.2⟩ i
  have external := boundary_disjoint_aux exact
    (fun j => Finset.card_pos.mp (by have enough := large j; omega)) apart i
  have off : v ∉ aux := fun used => Finset.disjoint_left.mp external inBlock used
  let w : ↥(blocks i) := ⟨v,inBlock⟩
  have aOff (different : x ≠ w) : a v = !(sign v) :=
    (agreesA v off).trans (grid_miss sign apart p w (px ▸ different))
  have bOff (different : y ≠ w) : b v = !(sign v) :=
    (agreesB v off).trans (grid_miss sign apart r w (ry ▸ different))
  have cOff (different : z ≠ w) : c v = !(sign v) :=
    (agreesC v off).trans (grid_miss sign apart s w (sz ▸ different))
  have rejected : m v = !(sign v) := by
    by_cases matchesX : x = w
    · exact majoritySecondThird _ _ _ _ (bOff (fun same => xy (matchesX.trans same.symm)))
        (cOff (fun same => xz (matchesX.trans same.symm)))
    by_cases matchesY : y = w
    · exact majorityFirstThird _ _ _ _ (aOff matchesX) (cOff (fun same => yz (matchesY.trans same.symm)))
    · exact majorityFirstSecond _ _ _ _ (aOff matchesX) (bOff matchesY)
  have impossible := selected.symm.trans rejected
  exact (by decide : ∀ b : Bool, b ≠ !b) _ impossible

theorem phaseChoices_card {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (q : Phase aux) :
    (phaseChoices f aux blocks sign q).card ≤ 2 ^ Fintype.card I := by
  classical
  let localChoices (i : I) := (phaseChoices f aux blocks sign q).image fun p => p i
  have sub : phaseChoices f aux blocks sign q ⊆ Fintype.piFinset localChoices := by
    intro p seen
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ seen
  calc
    _ ≤ (Fintype.piFinset localChoices).card := Finset.card_le_card sub
    _ = ∏ i, (localChoices i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : I, 2 := Finset.prod_le_prod fun i _ =>
      phaseChoices_coordinate exact large width apart q i
    _ = _ := by simp

theorem auxiliary_product_lower {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    (∏ i, (blocks i).card) ≤ 2 ^ aux.card * 2 ^ Fintype.card I := by
  classical
  let choices := phaseChoices f aux blocks sign
  have cover : (Finset.univ : Finset (Picks blocks)) ⊆ (Finset.univ : Finset (Phase aux)).biUnion choices := by
    intro p _
    obtain ⟨b,same,model⟩ := (exact _).mpr (grid_holds sign p)
    let q : Phase aux := fun v => b v.val
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,mem_phaseChoices.mpr ⟨b,same,fun _ _ => rfl,model⟩⟩
  calc
    _ = (Finset.univ : Finset (Picks blocks)).card := by simp [Fintype.card_pi]
    _ ≤ ((Finset.univ : Finset (Phase aux)).biUnion choices).card := Finset.card_le_card cover
    _ ≤ (Finset.univ : Finset (Phase aux)).card * 2 ^ Fintype.card I :=
      Finset.card_biUnion_le_card_mul _ _ _ fun q _ => phaseChoices_card exact large width apart q
    _ = _ := by simp

theorem auxiliary_equal_blocks_lower {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    {sign : Nat → Bool} {k : Nat} (exact : RepresentsAll f aux blocks sign)
    (size : ∀ i, (blocks i).card = 2 * k) (large : 2 ≤ k)
    (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) : k ^ Fintype.card I ≤ 2 ^ aux.card := by
  have lower := auxiliary_product_lower exact (fun i => by rw [size]; omega) width apart
  simp only [size, Finset.prod_const, Finset.card_univ, mul_pow] at lower
  rw [mul_comm (2 ^ Fintype.card I)] at lower
  exact Nat.le_of_mul_le_mul_right lower (Nat.two_pow_pos _)

theorem two_six_need_four {f : CNF Nat} {aux : Finset Nat} {blocks : Fin 2 → Finset Nat}
    {sign : Nat → Bool} (exact : RepresentsAll f aux blocks sign)
    (size : ∀ i, (blocks i).card = 6) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) : 4 ≤ aux.card := by
  have nine : 9 ≤ 2 ^ aux.card := by
    simpa using auxiliary_equal_blocks_lower (k := 3) exact size (by decide) width apart
  by_contra! few
  have eight : 2 ^ aux.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.phaseChoices_coordinate
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.auxiliary_product_lower
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.two_six_need_four
