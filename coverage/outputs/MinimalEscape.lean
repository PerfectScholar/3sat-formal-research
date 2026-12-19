
import K33Coverage
import BoundaryPeel
import DisjointShape

namespace CanonicalResidual.Coverage

open Cslib.Logic.PL SemanticSupport ConflictTransversal ConflictTransversal.ClassRelaxation
open BoundaryPeel DisjointShape

def DirectlyCovered (f : CNF Nat) : Prop := ∃ labels : Labels, Shape (directGraph f,labels)

def MinimalEscape (f : CNF Nat) : Prop :=
  Escape f ∧ ∀ g, Smaller g f → ¬ Escape g

theorem exists_minimal_escape : ∃ f, MinimalEscape f :=
  exists_minimal Escape ⟨K33.formula,K33.escape⟩

theorem smaller_fixed_route {f g : CNF Nat} (m : MinimalEscape f)
    (less : Smaller g f) (fixed : ChoiceLearning.Fixed 1 g) :
    (∃ b, ChoiceRelaxation.solve 1 g = some b) ∨ DirectlyCovered g := by
  cases h : ChoiceRelaxation.solve 1 g with
  | none =>
    exact Or.inr (Classical.byContradiction fun no => m.2 g less ⟨fixed,h,no⟩)
  | some b =>
    exact Or.inl ⟨b,rfl⟩

theorem smaller_normalized_side {f g : CNF Nat} {v : Nat} (m : MinimalEscape f)
    (sub : g.vars.toFinset ⊆ f.vars.toFinset.erase v) (live : v ∈ f.vars) :
    (∃ b, ChoiceRelaxation.solve 1 (ChoiceLearning.prepareThree 1 g) = some b) ∨
      DirectlyCovered (ChoiceLearning.prepareThree 1 g) :=
  smaller_fixed_route m (normalized_smaller sub live) (ChoiceLearning.prepareThree_fixed 1 g)

theorem smaller_pin_route {f : CNF Nat} (m : MinimalEscape f)
    {v : Nat} (live : v ∈ f.vars) (b : Bool) :
    (∃ b', ChoiceRelaxation.solve 1 (ChoiceLearning.prepareThree 1 (f.restrict v b)) = some b') ∨
      DirectlyCovered (ChoiceLearning.prepareThree 1 (f.restrict v b)) :=
  smaller_fixed_route m (pin_smaller f v b live) (ChoiceLearning.prepareThree_fixed 1 _)

/-- Both sides still miss #368. Minimality then supplies both Shape certificates.
The exact tagged disjoint-union premise is needed to glue those certificates on the original graph. -/
theorem no_two_stuck_disjoint_sides {f l r : CNF Nat} (m : MinimalEscape f)
    (ltL : Smaller l f) (ltR : Smaller r f)
    (fixedL : ChoiceLearning.Fixed 1 l) (fixedR : ChoiceLearning.Fixed 1 r)
    (noneL : ChoiceRelaxation.solve 1 l = none) (noneR : ChoiceRelaxation.solve 1 r = none)
    (renameL renameR : Vertex → Vertex) (injL : Function.Injective renameL) (injR : Function.Injective renameR)
    (apart : (mapGraph renameL (directGraph l)).1.flatten.Disjoint
      (mapGraph renameR (directGraph r)).1.flatten)
    (geometry : directGraph f = merge (mapGraph renameL (directGraph l)) (mapGraph renameR (directGraph r))) :
    False := by
  have coverL : DirectlyCovered l := (smaller_fixed_route m ltL fixedL).resolve_left
    (by simp [noneL])
  have coverR : DirectlyCovered r := (smaller_fixed_route m ltR fixedR).resolve_left
    (by simp [noneR])
  exact m.1.2.2 (geometry.symm ▸ shape_merge apart (map_shape injL coverL) (map_shape injR coverR))

end CanonicalResidual.Coverage

#print axioms CanonicalResidual.Coverage.exists_minimal_escape
#print axioms CanonicalResidual.Coverage.no_two_stuck_disjoint_sides
