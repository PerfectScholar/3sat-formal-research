
import HallForestIndex
import ResidualChoiceHallInducedExact

namespace CanonicalResidual.Coverage.HallForest

open Cslib.Logic.PL Finset HallSplit
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

theorem countRows (f : CNF Nat) : (labeled f).1.1.length = f.length := by
  simp [labeled,ConflictTransversal.encode,blocks]

def appendSlots (keep tail : CNF Nat) (edges : List (Color × Color)) (eq : edges.length = tail.length) :
    Fin keep.length ⊕ Fin edges.length ≃ At (labeled (keep ++ tail)) :=
  finSumFinEquiv.trans (finCongr (by rw [eq,countRows,List.length_append]))

theorem appendSlots_left (keep tail : CNF Nat) (edges : List (Color × Color)) (eq : edges.length = tail.length)
    (i : Fin keep.length) : (appendSlots keep tail edges eq (Sum.inl i)).val = i.val := by
  simp [appendSlots,finSumFinEquiv_apply_left]

theorem appendSlots_right (keep tail : CNF Nat) (edges : List (Color × Color)) (eq : edges.length = tail.length)
    (i : Fin edges.length) : (appendSlots keep tail edges eq (Sum.inr i)).val = keep.length + i.val := by
  simp [appendSlots,finSumFinEquiv_apply_right]

def retained (keep tail : CNF Nat) (edges : List (Color × Color)) (eq : edges.length = tail.length)
    (i : Fin keep.length) : Finset Color :=
  HallProbe.colors (labeled (keep ++ tail)) (appendSlots keep tail edges eq (Sum.inl i))

/-- A certificate checks the real suffix menus. The retained menus come from the
real input too, so private colors and unused old options need no hypothesis. -/
def actualExtension (keep tail : CNF Nat) (edges : List (Color × Color)) (arity : edges.length = tail.length)
    (valid : Fresh edges)
    (tailMenus : ∀ i : Fin edges.length, HallProbe.colors (labeled (keep ++ tail))
      (appendSlots keep tail edges arity (Sum.inr i)) = {edges[i.val].1,edges[i.val].2}) :
    Extension (contracted (retained keep tail edges arity) edges) (HallProbe.colors (labeled (keep ++ tail))) := by
  have e := indexedExtension (retained keep tail edges arity) edges valid
  have agrees : indexedMenus (retained keep tail edges arity) edges =
      HallProbe.colors (labeled (keep ++ tail)) ∘ appendSlots keep tail edges arity := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (tailMenus i).symm
  rw [agrees] at e
  exact e.trans (reindex (appendSlots keep tail edges arity) _)

theorem actual_cap {keep tail : CNF Nat} {edges : List (Color × Color)} {arity : edges.length = tail.length}
    (valid : Fresh edges)
    (tailMenus : ∀ i : Fin edges.length, HallProbe.colors (labeled (keep ++ tail))
      (appendSlots keep tail edges arity (Sum.inr i)) = {edges[i.val].1,edges[i.val].2})
    (cap : Nat) :
    within (labeled (keep ++ tail)) cap = true ↔
      ∀ s, gap (contracted (retained keep tail edges arity) edges) s ≤ (cap : Int) := by
  rw [HallProbe.within_hall]
  exact (actualExtension keep tail edges arity valid tailMenus).within_iff _

theorem actual_core {keep tail : CNF Nat} {edges : List (Color × Color)} {arity : edges.length = tail.length}
    (valid : Fresh edges)
    (tailMenus : ∀ i : Fin edges.length, HallProbe.colors (labeled (keep ++ tail))
      (appendSlots keep tail edges arity (Sum.inr i)) = {edges[i.val].1,edges[i.val].2})
    {d : Nat} {s : Finset (Fin keep.length)}
    (old : Maximum (contracted (retained keep tail edges arity) edges) (d : Int))
    (hit : gap (contracted (retained keep tail edges arity) edges) s = (d : Int))
    (least : ∀ r, gap (contracted (retained keep tail edges arity) edges) r = (d : Int) → s ⊆ r)
    (i : At (labeled (keep ++ tail))) :
    i.val ∈ HallProbe.core (labeled (keep ++ tail)) d ↔
      i ∈ (actualExtension keep tail edges arity valid tailMenus).lift s := by
  let e := actualExtension keep tail edges arity valid tailMenus
  obtain ⟨lifted,smallest⟩ := e.least_core old hit least
  exact HallProbe.core_exact ((e.within_iff (d : Int)).mpr old.1) lifted smallest i

end CanonicalResidual.Coverage.HallForest

#print axioms CanonicalResidual.Coverage.HallForest.actual_cap
#print axioms CanonicalResidual.Coverage.HallForest.actual_core
