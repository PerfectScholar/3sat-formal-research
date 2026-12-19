import ResidualNonGrowingPivotTwoShared

namespace CanonicalResidual.NonGrowingPivot.Overlap.TwoShared.Lower

open Cslib.Logic.PL

set_option maxHeartbeats 2900000

def bits (a : Fin 16) (v : Fin 4) : Bool := Nat.testBit a.val v.val

def count (a : Fin 16) : Nat := ((List.finRange 4).filter (bits a)).length

def critical : Finset (Fin 16) := {1,2,4,8,7,11,13,14}

theorem critical_card : critical.card = 8 := by decide +kernel

private theorem critical_outside (a : Fin 16) (h : a ∈ critical) : count a ≠ 2 := by
  have checked : ∀ x : Fin 16, x ∈ critical → count x ≠ 2 := by decide +kernel
  exact checked a h

/-- Distinct assignments of weight one or three agree with a weight-two assignment
on all coordinates on which they agree with each other. -/
theorem middle_on_agreement (x y : Fin 16) (hx : x ∈ critical) (hy : y ∈ critical)
    (different : x ≠ y) :
    ∃ z : Fin 16, count z = 2 ∧ ∀ v : Fin 4, bits x v = bits y v → bits z v = bits x v := by
  have checked : ∀ x y : Fin 16, x ∈ critical → y ∈ critical → x ≠ y →
      ∃ z : Fin 16, count z = 2 ∧ ∀ v : Fin 4, bits x v = bits y v → bits z v = bits x v := by
    decide +kernel
  exact checked x y hx hy different

theorem length_lower (f : CNF (Fin 4))
    (precise : ∀ a : Fin 16, f.eval (bits a) = true ↔ count a = 2) : 8 ≤ f.length := by
  classical
  have missing (a : {a : Fin 16 // a ∈ critical}) : ∃ r ∈ f, r.eval (bits a.val) = false := by
    by_contra none
    have accepted : f.eval (bits a.val) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      cases decision : r.eval (bits a.val)
      · exact (none ⟨r,hr,decision⟩).elim
      · rfl
    exact critical_outside a.val a.property ((precise _).mp accepted)
  choose row inFormula rejects using missing
  have injective : Function.Injective row := by
    intro a b same
    apply Subtype.ext
    by_contra diff
    obtain ⟨z,exactTwo,agree⟩ :=
      middle_on_agreement a.val b.val a.property b.property diff
    obtain ⟨lit,here,trueAtZ⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp ((precise _).mpr exactTwo) (row a) (inFormula a))
    have aWrong (h : bits a.val lit.1 = lit.2) : False := by
      have yes : (row a).eval (bits a.val) = true := (Clause.eval_eq_true_iff ..).mpr ⟨lit,here,h⟩
      rw [rejects a] at yes
      exact Bool.noConfusion yes
    have bWrong (h : bits b.val lit.1 = lit.2) : False := by
      have yes : (row b).eval (bits b.val) = true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨lit,same ▸ here,h⟩
      rw [rejects b] at yes
      exact Bool.noConfusion yes
    have agreeHere : bits a.val lit.1 = bits b.val lit.1 := by
      cases h : lit.2 <;> cases ha : bits a.val lit.1 <;> cases hb : bits b.val lit.1 <;>
        first | rfl | exact (aWrong (ha.trans h.symm)).elim | exact (bWrong (hb.trans h.symm)).elim
    exact aWrong ((agree _ agreeHere).symm.trans trueAtZ)
  have contained : critical.attach.image row ⊆ f.toFinset := by
    intro r chosen
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp chosen
    exact List.mem_toFinset.mpr (inFormula a)
  have countLo := (Finset.card_le_card contained).trans (List.toFinset_card_le f)
  rwa [Finset.card_image_of_injective _ injective,Finset.card_attach,critical_card] at countLo

def equalSums (a : Fin 16) : Prop :=
  weight (bits a 0) + weight (bits a 1) = weight (bits a 2) + weight (bits a 3)

private def flipCode (a : Fin 16) : Fin 16 :=
  ⟨(a.val ^^^ 12) % 16,Nat.mod_lt _ (by decide)⟩

private def flipAssignment (a : Fin 4 → Bool) (v : Fin 4) : Bool :=
  if v.val < 2 then a v else !a v

private theorem flipCode_exact (a : Fin 16) : bits (flipCode a) = flipAssignment (bits a) := by
  have checked : ∀ a : Fin 16, ∀ v : Fin 4,
      bits (flipCode a) v = flipAssignment (bits a) v := by decide +kernel
  exact funext (checked a)

private theorem flipCode_weight (a : Fin 16) : equalSums (flipCode a) ↔ count a = 2 := by
  have checked : ∀ a : Fin 16,
      (weight (bits (flipCode a) 0) + weight (bits (flipCode a) 1) =
        weight (bits (flipCode a) 2) + weight (bits (flipCode a) 3)) ↔ count a = 2 := by
    decide +kernel
  exact checked a

private def flipSign (l : Literal (Fin 4)) : Literal (Fin 4) :=
  (l.1,if l.1.val < 2 then l.2 else !l.2)

private theorem flipSign_eval (a : Fin 4 → Bool) (l : Literal (Fin 4)) :
    (flipSign l).eval a = l.eval (flipAssignment a) := by
  by_cases left : l.1.val < 2
  · simp [flipSign,flipAssignment,Literal.eval,left]
  · cases hl : l.2 <;> cases ha : a l.1 <;> simp [flipSign,flipAssignment,Literal.eval,left,hl,ha]

private theorem flipClause_eval (a : Fin 4 → Bool) (r : Clause (Fin 4)) :
    Clause.eval a (r.map flipSign) = r.eval (flipAssignment a) := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons,Clause.eval_cons,flipSign_eval,ih]

private theorem flipFormula_eval (a : Fin 4 → Bool) (f : CNF (Fin 4)) :
    CNF.eval a (f.map (List.map flipSign)) = f.eval (flipAssignment a) := by
  induction f with
  | nil => rfl
  | cons r rest ih => simp only [List.map_cons,CNF.eval_cons,flipClause_eval,ih]

/-- Eight clauses are necessary for equal pair sums when there are no auxiliary names. -/
theorem equality_length_lower (f : CNF (Fin 4))
    (precise : ∀ a : Fin 16, f.eval (bits a) = true ↔ equalSums a) : 8 ≤ f.length := by
  have lower := length_lower (f.map (List.map flipSign)) (fun a => by
    rw [flipFormula_eval,← flipCode_exact]
    exact (precise (flipCode a)).trans (flipCode_weight a))
  simpa only [List.length_map] using lower

end CanonicalResidual.NonGrowingPivot.Overlap.TwoShared.Lower
