import ResidualJointBoundaryCount

/-! For disjoint four-literal blocks the auxiliary bound is attained for every number of blocks. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL

def fourBlocks {n : Nat} (i : Fin n) : Finset Nat :=
  (Finset.range 4).image fun j => 5 * i.val + j

def fourAux (n : Nat) : Finset Nat :=
  (Finset.univ : Finset (Fin n)).image fun i => 5 * i.val + 4

def fourGadget (base : Nat) : CNF Nat :=
  [[(base,true),(base+1,true),(base+4,true)],
   [(base+2,true),(base+3,true),(base+4,false)]]

def fourFormula (n : Nat) : CNF Nat :=
  (List.finRange n).flatMap fun i => fourGadget (5 * i.val)

private theorem mem_fourBlocks {n : Nat} (i : Fin n) (v : Nat) :
    v ∈ fourBlocks i ↔ ∃ j < 4, 5 * i.val + j = v := by
  simp [fourBlocks]

private theorem mem_fourAux {n v : Nat} :
    v ∈ fourAux n ↔ ∃ i : Fin n, 5 * i.val + 4 = v := by
  simp [fourAux]

theorem fourBlocks_card {n : Nat} (i : Fin n) : (fourBlocks i).card = 4 := by
  unfold fourBlocks
  rw [Finset.card_image_of_injective _ (by
    intro x y same
    change 5 * i.val + x = 5 * i.val + y at same
    omega), Finset.card_range]

theorem fourAux_card (n : Nat) : (fourAux n).card = n := by
  unfold fourAux
  rw [Finset.card_image_of_injective _ (by
    intro i j same
    change 5 * i.val + 4 = 5 * j.val + 4 at same
    exact Fin.ext (by omega))]
  simp

theorem fourBlocks_disjoint (n : Nat) : Pairwise fun i j : Fin n => Disjoint (fourBlocks i) (fourBlocks j) := by
  intro i j different
  apply Finset.disjoint_left.mpr
  intro v left right
  obtain ⟨p,pSmall,hp⟩ := (mem_fourBlocks _ _).mp left
  obtain ⟨q,qSmall,hq⟩ := (mem_fourBlocks _ _).mp right
  exact different (Fin.ext (by omega))

theorem fourBlocks_external {n : Nat} (i : Fin n) : Disjoint (fourBlocks i) (fourAux n) := by
  apply Finset.disjoint_left.mpr
  intro v left right
  obtain ⟨p,small,hp⟩ := (mem_fourBlocks _ _).mp left
  obtain ⟨j,hj⟩ := mem_fourAux.mp right
  omega

theorem fourFormula_shape (n : Nat) : (fourFormula n).length = 2 * n ∧
    ∀ r ∈ fourFormula n, r.length = 3 := by
  constructor
  · simp [fourFormula, List.length_flatMap, fourGadget, Nat.mul_comm]
  · intro r used
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
    simp only [fourGadget,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;> rfl

private theorem gadget_eval (base : Nat) (a : Nat → Bool) :
    (fourGadget base).eval a = true ↔
      ((a base = true ∨ a (base+1) = true) ∨ a (base+4) = true) ∧
      ((a (base+2) = true ∨ a (base+3) = true) ∨ a (base+4) = false) := by
  simp [fourGadget,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_eq_true,or_assoc]

private theorem block_eval {n : Nat} (i : Fin n) (a : Nat → Bool) :
    (∃ v ∈ fourBlocks i, a v = true) ↔
      (a (5*i.val) = true ∨ a (5*i.val+1) = true) ∨
      (a (5*i.val+2) = true ∨ a (5*i.val+3) = true) := by
  constructor
  · rintro ⟨v,inside,on⟩
    obtain ⟨j,small,rfl⟩ := (mem_fourBlocks i v).mp inside
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases casesJ with rfl | rfl | rfl | rfl <;> tauto
  · intro on
    rcases on with (on | on) | (on | on)
    · exact ⟨_,(mem_fourBlocks _ _).mpr ⟨0,by decide,rfl⟩,on⟩
    · exact ⟨_,(mem_fourBlocks _ _).mpr ⟨1,by decide,rfl⟩,on⟩
    · exact ⟨_,(mem_fourBlocks _ _).mpr ⟨2,by decide,rfl⟩,on⟩
    · exact ⟨_,(mem_fourBlocks _ _).mpr ⟨3,by decide,rfl⟩,on⟩

private theorem formula_eval (n : Nat) (a : Nat → Bool) :
    (fourFormula n).eval a = true ↔ ∀ i : Fin n, (fourGadget (5*i.val)).eval a = true := by
  simp [fourFormula,CNF.eval_flatMap_eq_true_iff,List.mem_finRange]

theorem fourFormula_exact (n : Nat) : RepresentsAll (fourFormula n) (fourAux n) (fourBlocks (n := n))
    (fun _ => true) := by
  intro a
  have outside (i : Fin n) {j : Nat} (small : j < 4) : 5*i.val+j ∉ fourAux n :=
    fun used => Finset.disjoint_left.mp (fourBlocks_external i)
      ((mem_fourBlocks i _).mpr ⟨j,small,rfl⟩) used
  have outsideBase (i : Fin n) : 5*i.val ∉ fourAux n := by
    simpa using outside i (j := 0) (by decide)
  constructor
  · rintro ⟨b,agrees,model⟩ i
    have gadget := (gadget_eval ..).mp ((formula_eval n b).mp model i)
    rw [agrees _ (outsideBase i),agrees _ (outside i (j := 1) (by decide)),
      agrees _ (outside i (j := 2) (by decide)),agrees _ (outside i (j := 3) (by decide))] at gadget
    apply (block_eval i a).mpr
    cases bit : b (5*i.val+4) <;> simp [bit] at gadget ⊢ <;> tauto
  · intro accepts
    let b (v : Nat) := if v ∈ fourAux n then !(a (5*(v/5)) || a (5*(v/5)+1)) else a v
    have agrees (v : Nat) (free : v ∉ fourAux n) : b v = a v := by simp [b,free]
    refine ⟨b,agrees,(formula_eval n b).mpr ?_⟩
    intro i
    have used : 5*i.val+4 ∈ fourAux n := mem_fourAux.mpr ⟨i,rfl⟩
    have offset : (5*i.val+4)/5 = i.val := by omega
    have extension : b (5*i.val+4) = !(a (5*i.val) || a (5*i.val+1)) := by
      simp [b,used,offset]
    apply (gadget_eval ..).mpr
    rw [agrees _ (outsideBase i),agrees _ (outside i (j := 1) (by decide)),
      agrees _ (outside i (j := 2) (by decide)),agrees _ (outside i (j := 3) (by decide)),extension]
    have selected := (block_eval i a).mp (accepts i)
    cases first : a (5*i.val) <;> cases second : a (5*i.val+1) <;>
      simp [first,second] at selected ⊢
    exact selected

theorem four_family_minimum (n : Nat) {f : CNF Nat} {aux : Finset Nat} {sign : Nat → Bool}
    (exact : RepresentsAll f aux (fourBlocks (n := n)) sign)
    (width : ∀ r ∈ f, r.length ≤ 3) : n ≤ aux.card := by
  have powers : 2 ^ n ≤ 2 ^ aux.card := by
    simpa using auxiliary_equal_blocks_lower (k := 2) exact fourBlocks_card (by decide)
      width (fourBlocks_disjoint n)
  exact (Nat.pow_le_pow_iff_right (by decide)).mp powers

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.fourFormula_exact
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.four_family_minimum
