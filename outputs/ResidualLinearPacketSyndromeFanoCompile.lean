import ResidualLinearPacketSyndromeFanoGeometry

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

theorem staged_tables (flip : Bool) : Closure.staged (menus flip) = expected flip := by
  have table : Closure.staged (menus flip) =
      (Syndrome.target explicitBoard (menus flip),(menus flip).map (Closure.pack explicitBoard),[]) := by
    simp only [Closure.staged,explicit_board]
  rw [table]
  cases flip <;> decide +kernel

theorem expected_fixed (flip : Bool) : PairClosure.close (expected flip) = expected flip := by
  have regularized : PairClosure.regularize (expected flip) = expected flip := by
    cases flip <;> decide +kernel
  have quiet : PairClosure.quiet (expected flip) = true := by
    cases flip <;> decide +kernel
  have fixed : PairClosure.step (expected flip) = expected flip := by simp [PairClosure.step,quiet]
  have iterated (n : Nat) : (PairClosure.step^[n]) (expected flip) = expected flip := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]
  unfold PairClosure.close
  rw [regularized]
  exact iterated _

theorem closed_tables (flip : Bool) :
    Closure.closed (menus flip) = PairClosure.asInstance (expected flip) := by
  rw [Closure.closed,staged_tables,expected_fixed]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
