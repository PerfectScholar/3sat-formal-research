import ResidualGuardedParityDelayedSyndromeCNFParityCutElimination
import ResidualCNFParityEliminationNative

/-! The width-checked polynomial implementation gives the exact projection on the fixture. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL
open Cofactor (Assignment)

theorem numeric_projectThree_empty (m : Nat) :
    ParityElimination.projectThree (numericBindings m) (numericFormula m) = [] := by
  rw [ParityElimination.projectThree_eq _ _ (fun r hr => (numeric_width m r hr).le)]
  exact numeric_projection_empty m

theorem numeric_projectThree_context (m : Nat) (f : CNF Nat) (a : Assignment)
    (width : ∀ row ∈ f, row.length ≤ 3) :
    (ParityElimination.projectThree (numericBindings m) (numericFormula m ++ f)).eval a = true ↔
      ∃ model : Assignment, (numericFormula m ++ f).eval model = true ∧
        ∀ v, ParityElimination.lookup (numericBindings m) v = none → model v = a v := by
  have allWidth : ∀ r ∈ numericFormula m ++ f, r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with before | after
    · exact (numeric_width m r before).le
    · exact width r after
  rw [ParityElimination.projectThree_eq _ _ allWidth]
  exact numeric_projection_context m f a

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_projectThree_empty
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_projectThree_context
