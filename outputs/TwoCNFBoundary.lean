import PolarityRejectionParityCNF
import AffineHullBlindCNF

/-! Even parity on three bits is invisible to all one- and two-coordinate consequences. -/

namespace TwoCNFBoundary

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (decode)
open Cslib.Logic.PL

def parity3 : CNF (Fin 3) := PolarityProjection.xorRows (0 : Fin 3) 1 2

theorem every_pair_extends (a b : Fin 3) (x : Fin 3 → Bool) :
    ∃ y : Fin 3 → Bool, parity3.eval y = true ∧ y a = x a ∧ y b = x b := by
  have all : ∀ a b : Fin 3, ∀ x : Fin 3 → Bool,
      ∃ y : Fin 3 → Bool, parity3.eval y = true ∧ y a = x a ∧ y b = x b := by decide
  exact all a b x

theorem no_nontrivial_binary_consequence (a b : Fin 3) (test : Bool → Bool → Prop)
    (holds : ∀ x, parity3.eval x = true → test (x a) (x b)) :
    ∀ x : Fin 3 → Bool, test (x a) (x b) := by
  intro x
  obtain ⟨y, parity, left, right⟩ := every_pair_extends a b x
  simpa only [left, right] using holds y parity

theorem actual_ternary_relation (x : Fin 3 → F₂) :
    parity3.eval (decode x) = true ↔ x 0 + x 1 + x 2 = 0 := by
  have all : ∀ x : Fin 3 → F₂,
      parity3.eval (decode x) = true ↔ x 0 + x 1 + x 2 = 0 := by decide
  exact all x

theorem excludes_some_assignment : ∃ x : Fin 3 → Bool, parity3.eval x = false := by
  refine ⟨fun i => decide (i = 0), ?_⟩
  decide

end TwoCNFBoundary

#print axioms TwoCNFBoundary.no_nontrivial_binary_consequence
#print axioms TwoCNFBoundary.actual_ternary_relation
