import ResidualConflictTransversal
import Mathlib.Data.Fintype.Card

/-! Without hidden variables, each forbidden cross pair needs a distinct
clause, even if the CNF is permitted to use long clauses. -/
namespace CanonicalResidual.ConflictTransversal.Rectangle

open Cslib.Logic.PL

set_option maxHeartbeats 2150000

def single (x i : Nat) : Bool := i == x
def pair (x y i : Nat) : Bool := single x i || single y i

private theorem misses_lit {r : Clause Nat} {a : Nat → Bool} (bad : r.eval a = false)
    {l : Literal Nat} (used : l ∈ r) : a l.1 ≠ l.2 := by
  intro yes
  exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,yes⟩))

private theorem forced_literal {r : Clause Nat} {x y : Nat}
    (repair : r.eval (single y) = true) (bad : r.eval (pair x y) = false) :
    (x,false) ∈ r := by
  obtain ⟨⟨i,s⟩,used,on⟩ := (Clause.eval_eq_true_iff ..).mp repair
  have off := misses_lit bad used
  by_cases same : i = x
  · subst i
    have high : pair x y x = true := by simp [pair,single]
    have low : s = false := by
      cases s <;> simp_all
    exact low ▸ used
  · have common : pair x y i = single y i := by simp [pair,single,same]
    exact (off (common.trans on)).elim

private theorem exactly_pair {r : Clause Nat} {x y : Nat}
    (left : r.eval (single x) = true) (right : r.eval (single y) = true)
    (bad : r.eval (pair x y) = false) : (x,false) ∈ r ∧ (y,false) ∈ r := by
  have swapped : pair x y = pair y x := by funext i; exact Bool.or_comm _ _
  exact ⟨forced_literal right bad,forced_literal left (swapped ▸ bad)⟩

theorem rectangle_clause_lower {p q : Nat} {left : Fin p → Nat} {right : Fin q → Nat}
    (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (disjoint : ∀ i j,left i ≠ right j) (f : CNF Nat)
    (singleLeft : ∀ i,f.eval (single (left i)) = true)
    (singleRight : ∀ j,f.eval (single (right j)) = true)
    (forbidden : ∀ i j,f.eval (pair (left i) (right j)) = false) :
    p*q ≤ f.length := by
  classical
  have missed (ij : Fin p × Fin q) : ∃ c ∈ f,c.eval (pair (left ij.1) (right ij.2)) = false := by
    have absent : ¬ ∀ c ∈ f,c.eval (pair (left ij.1) (right ij.2)) = true := by
      intro yes
      exact Bool.false_ne_true ((forbidden ij.1 ij.2).symm.trans ((CNF.eval_eq_true_iff ..).mpr yes))
    push Not at absent
    obtain ⟨c,inF,bad⟩ := absent
    exact ⟨c,inF,Bool.eq_false_iff.mpr bad⟩
  choose row member failed using missed
  let pick (ij : Fin p × Fin q) : f.toFinset := ⟨row ij,List.mem_toFinset.mpr (member ij)⟩
  have distinct : Function.Injective pick := by
    intro a b equal
    have same : row a = row b := congrArg Subtype.val equal
    have contains := exactly_pair ((CNF.eval_eq_true_iff ..).mp (singleLeft a.1) _ (member a))
      ((CNF.eval_eq_true_iff ..).mp (singleRight a.2) _ (member a)) (failed a)
    rw [same] at contains
    have read (v : Nat) (used : (v,false) ∈ row b) : v = left b.1 ∨ v = right b.2 := by
      have no : pair (left b.1) (right b.2) v ≠ false := misses_lit (failed b) used
      have hit : pair (left b.1) (right b.2) v = true := by simpa using no
      simpa [pair,single] using hit
    apply Prod.ext
    · exact leftInj ((read _ contains.1).resolve_right (disjoint _ _))
    · exact rightInj ((read _ contains.2).resolve_left (Ne.symm (disjoint _ _)))
  have count := Fintype.card_le_of_injective pick distinct
  have lower : p*q ≤ f.toFinset.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using count
  exact lower.trans (List.toFinset_card_le f)

end CanonicalResidual.ConflictTransversal.Rectangle
