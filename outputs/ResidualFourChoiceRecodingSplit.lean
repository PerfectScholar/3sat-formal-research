import ResidualFourChoiceRecodingCompile

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

open Cslib.Logic.PL

def choiceIndex (x : Choice) : Fin 4 :=
  if x.1 then (if x.2 then 3 else 2) else (if x.2 then 1 else 0)

def fromIndex (i : Fin 4) : Choice := (decide (2 ≤ i.val),decide (i.val % 2 = 1))

theorem fromIndex_inverse : ∀ x : Choice, fromIndex (choiceIndex x) = x := by decide +kernel

theorem choiceIndex_inverse : ∀ i : Fin 4, choiceIndex (fromIndex i) = i := by decide +kernel

private def denyRow {n : Nat} (i j : Fin n) (x y : Choice) : Clause (SplitNames n) :=
  [(.inl (i,choiceIndex x),false),(.inl (j,choiceIndex y),false)]

def negativeRows {n : Nat} (edges : Edges n) : CNF (SplitNames n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => choices.flatMap fun x =>
    (choices.filter fun y => !(edges i j x y)).map (denyRow i j x)

def splitWithEdges {n : Nat} (edges : Edges n) : CNF (SplitNames n) := splitInput n ++ negativeRows edges

private theorem denyRow_eval {n : Nat} (i j : Fin n) (x y : Choice) (a : Assignment n 4)
    (p : Fin n → Bool) :
    (denyRow i j x y).eval (Sum.elim a p) = true ↔
      ¬ (a (i,choiceIndex x) = true ∧ a (j,choiceIndex y) = true) := by
  simp [denyRow,Clause.eval_cons,Bool.or_eq_true]
  cases a (i,choiceIndex x) <;> cases a (j,choiceIndex y) <;> decide

private theorem negativeRows_eval {n : Nat} (edges : Edges n) (a : Assignment n 4)
    (p : Fin n → Bool) :
    (negativeRows edges).eval (Sum.elim a p) = true ↔
      ∀ i j x y, a (i,choiceIndex x) = true → a (j,choiceIndex y) = true → edges i j x y = true := by
  constructor
  · intro valid i j x y ax ay
    apply Bool.eq_true_of_not_eq_false
    intro off
    have used : denyRow i j x y ∈ negativeRows edges :=
      List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
        ⟨j,List.mem_finRange j,List.mem_flatMap.mpr ⟨x,mem_choices x,List.mem_map.mpr
          ⟨y,List.mem_filter.mpr ⟨mem_choices y,by simp [off]⟩,rfl⟩⟩⟩⟩
    exact (denyRow_eval i j x y a p).mp ((CNF.eval_eq_true_iff ..).mp valid _ used) ⟨ax,ay⟩
  · intro valid
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp used
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hj
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have off : edges i j x y = false := by simpa using (List.mem_filter.mp hy).2
    exact (denyRow_eval i j x y a p).mpr (fun ⟨ax,ay⟩ => Bool.false_ne_true (off.symm.trans (valid i j x y ax ay)))

theorem splitWithEdges_exact {n : Nat} (edges : Edges n) :
    (splitWithEdges edges).Satisfiable ↔ ∃ a, original edges a := by
  classical
  constructor
  · rintro ⟨val,model⟩
    let a : Assignment n 4 := fun i => val (.inl i)
    let p : Fin n → Bool := fun i => val (.inr i)
    have eq : Sum.elim a p = val := by funext v; cases v <;> rfl
    rw [← eq,splitWithEdges,CNF.eval_append,Bool.and_eq_true_iff] at model
    have localHit := (splitInput_projects a).mp ⟨p,model.1⟩
    choose w hw using localHit
    have compatible := (negativeRows_eval edges a p).mp model.2
    refine ⟨fun i => fromIndex (w i),fun i j => compatible i j _ _ ?_ ?_⟩ <;>
      simp only [choiceIndex_inverse,hw]
  · rintro ⟨a,model⟩
    let w : Word n 4 := fun i => choiceIndex (a i)
    obtain ⟨p,projected⟩ := (splitInput_projects (oneHot w)).mpr (oneHot_goal w)
    refine ⟨Sum.elim (oneHot w) p,?_⟩
    rw [splitWithEdges,CNF.eval_append,Bool.and_eq_true_iff]
    refine ⟨projected,(negativeRows_eval edges _ _).mpr (fun i j x y hx hy => ?_)⟩
    have eqX : x = a i := by
      simpa only [oneHot,w,decide_eq_true_eq,fromIndex_inverse] using
        congrArg fromIndex (show choiceIndex x = choiceIndex (a i) from of_decide_eq_true hx)
    have eqY : y = a j := by
      simpa only [oneHot,w,decide_eq_true_eq,fromIndex_inverse] using
        congrArg fromIndex (show choiceIndex y = choiceIndex (a j) from of_decide_eq_true hy)
    exact eqX.symm ▸ eqY.symm ▸ model i j

theorem solveSplitWithEdges_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveRecoded edges = some b) : b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveRecoded_exact answer).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

