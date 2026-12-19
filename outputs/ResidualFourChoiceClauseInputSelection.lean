import ResidualFourChoiceClauseInput

/-! Preserve the selected occurrences when passing between a formula model
    and the occurrence table, including previously fixed choices. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput

open Cslib.Logic.PL
open ConflictTransversal (actual)

theorem model_selected_literal {f : CNF Nat} {w : Fin (compile f).length → Choice}
    (model : original (read (compile f)) w) (i : Fin (compile f).length) :
    ∃ l, actual f (position i (w i)) = some l :=
  has_literal (model i i)

theorem model_assignment {f : CNF Nat} {w : Fin (compile f).length → Choice}
    (model : original (read (compile f)) w) :
    ∃ a : Nat → Bool, f.eval a = true ∧
      ∀ i l, actual f (position i (w i)) = some l → a l.1 = l.2 := by
  let a (x : Nat) := (List.finRange (compile f).length).any fun i =>
    actual f (position i (w i)) == some (x,true)
  have holds (i : Fin (compile f).length) (l : Literal Nat)
      (present : actual f (position i (w i)) = some l) : a l.1 = l.2 := by
    cases sg : l.2 with
    | true =>
        have eq : l = (l.1,true) := Prod.ext rfl sg
        exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,beq_iff_eq.mpr (present.trans (congrArg some eq))⟩
    | false =>
        apply Bool.eq_false_of_not_eq_true
        intro on
        obtain ⟨j,_,yes⟩ := List.any_eq_true.mp on
        have other : actual f (position j (w j)) = some (l.1,true) := beq_iff_eq.mp yes
        have together := model i j
        rw [compile_cell,present,other] at together
        have contradiction := (literalCompatible_exact ..).mp together rfl
        simp [sg] at contradiction
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,holds⟩
  intro r used
  obtain ⟨k,located⟩ := List.mem_iff_getElem?.mp used
  have hk : k < (compile f).length := by simpa using (List.getElem?_eq_some_iff.mp located).1
  let i : Fin (compile f).length := ⟨k,hk⟩
  obtain ⟨l,hit⟩ := model_selected_literal model i
  have inRow : r[(choiceIndex (w i)).val]? = some l := by
    simpa [actual,position,i,located] using hit
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_of_getElem? inRow,holds i l hit⟩

theorem assignment_with_pins {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {a : Nat → Bool} (sat : f.eval a = true)
    (fix : Fin (compile f).length → Option Choice)
    (good : ∀ i x, fix i = some x → ∃ l, actual f (position i x) = some l ∧ a l.1 = l.2) :
    ∃ w, original (read (compile f)) w ∧ ∀ i x, fix i = some x → w i = x := by
  classical
  have witness (i : Fin (compile f).length) :
      ∃ x l, actual f (position i x) = some l ∧ a l.1 = l.2 := by
    have inBounds : i.val < f.length := by simpa using i.isLt
    let r := f[i.val]
    have inF : r ∈ f := List.getElem_mem inBounds
    obtain ⟨l,hL,trueL⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ inF)
    obtain ⟨j,atSlot⟩ := List.mem_iff_getElem?.mp hL
    have hj := (List.getElem?_eq_some_iff.mp atSlot).1
    have small : j < 4 := by have bound := width r inF; omega
    have atRow : f[i.val]? = some r := List.getElem?_eq_getElem inBounds
    exact ⟨fromIndex ⟨j,small⟩,l,by simp [position,actual,choiceIndex_inverse,atRow,atSlot],trueL⟩
  let w (i : Fin (compile f).length) := (fix i).getD (Classical.choose (witness i))
  have fit (i : Fin (compile f).length) :
      ∃ l, actual f (position i (w i)) = some l ∧ a l.1 = l.2 := by
    cases hit : fix i with
    | none => simpa [w,hit] using Classical.choose_spec (witness i)
    | some x => simpa [w,hit] using good i x hit
  refine ⟨w,?_ ,fun i x h => by simp [w,h]⟩
  intro i j
  obtain ⟨l,hl,vl⟩ := fit i
  obtain ⟨m,hm,vm⟩ := fit j
  rw [compile_cell,hl,hm]
  exact (literalCompatible_exact ..).mpr fun h => vl.symm.trans (h ▸ vm)

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
