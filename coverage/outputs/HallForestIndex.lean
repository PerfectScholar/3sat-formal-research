
import HallForest

namespace CanonicalResidual.Coverage.HallForest

open Finset ChoiceCapacity.HallCore HallSplit

private def step (I : Type) (n : Nat) : Option (I ⊕ Fin n) ≃ I ⊕ Fin (n+1) where
  toFun
    | none => Sum.inr 0
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr j) => Sum.inr j.succ
  invFun
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr j => Fin.cases none (fun k => some (Sum.inr k)) j
  left_inv := by
    rintro (_ | (_ | _)) <;> simp
  right_inv := by
    rintro (i | j)
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp

def slots (I : Type) : (n : Nat) → Rows I n ≃ I ⊕ Fin n
  | 0 => {
      toFun := Sum.inl
      invFun := fun x => x.elim id Fin.elim0
      left_inv := fun _ => rfl
      right_inv := by rintro (i | j); exact rfl; exact Fin.elim0 j
    }
  | n+1 => (Equiv.optionCongr (slots I n)).trans (step I n)

theorem slots_zero {I : Type} (i : I) : slots I 0 i = Sum.inl i := rfl

theorem slots_none (I : Type) (n : Nat) :
    slots I (n+1) (none : Option (Rows I n)) = Sum.inr 0 := rfl

theorem slots_some {I : Type} {n : Nat} (r : Rows I n) :
    slots I (n+1) (some r : Option (Rows I n)) =
    (slots I n r).elim Sum.inl (fun j => Sum.inr j.succ) := by
  change (step I n) (some (slots I n r)) = _
  generalize slots I n r = j
  cases j <;> rfl

variable {I C : Type} [DecidableEq I] [Fintype I] [DecidableEq C]

def indexedMenus (t : I → Finset C) (edges : List (C × C)) : I ⊕ Fin edges.length → Finset C
  | Sum.inl i => t i
  | Sum.inr j => {edges[j.val].1,edges[j.val].2}

theorem indexed_agrees (t : I → Finset C) (edges : List (C × C)) :
    menus t edges = indexedMenus t edges ∘ slots I edges.length := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    obtain ⟨child,parent⟩ := edge
    funext i
    change Option (Rows I rest.length) at i
    cases i with
    | none => rfl
    | some r =>
      change menus t rest r = indexedMenus t ((child,parent)::rest) (slots I (rest.length+1) (some r))
      rw [slots_some,ih]
      simp only [Function.comp_apply]
      generalize slots I rest.length r = j
      cases j <;> rfl

def indexedExtension (t : I → Finset C) (edges : List (C × C)) (valid : Fresh edges) :
    Extension (contracted t edges) (indexedMenus t edges) := by
  have e := forestExtension t edges valid
  rw [indexed_agrees] at e
  exact e.trans (reindex (slots I edges.length) (indexedMenus t edges))

end CanonicalResidual.Coverage.HallForest

#print axioms CanonicalResidual.Coverage.HallForest.indexedExtension

