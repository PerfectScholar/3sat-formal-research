import ResidualColourPaletteBoundaryGateWitnessBlockerBranches

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope)
open WitnessDefault (ChoiceRow binary)

set_option maxRecDepth 7500
set_option maxHeartbeats 1700000

private def atom (n : Nat) : Literal Nat := (n,true)
private def left : ChoiceRow := [atom 2,atom 3,atom 4]
private def right : ChoiceRow := [atom 5,atom 6,atom 7]
private def anchor : ChoiceRow := [atom 0]
private def evenSide (n : Nat) : Bool := n ≥ 2 && n < 5
private def oddSide (n : Nat) : Bool := n ≥ 5 && n < 8

private def crossWide (a b : Nat) : Bool :=
  (evenSide a && oddSide b) || (oddSide a && evenSide b)

private def pair (a b x y : Nat) : Bool :=
  (a == x && b == y) || (b == x && a == y)

private def greedyBlock (n : Nat) : Bool := n == 2 || n == 3 || n == 5 || n == 6

private def greedyAlternate (n : Nat) : Bool := n == 4 || n == 7

private def greedyAllows (a b : Nat) : Bool :=
  !((a == 0 && greedyBlock b) || (b == 0 && greedyBlock a)) &&
    !((a == 8 && greedyAlternate b) || (b == 8 && greedyAlternate a)) &&
    (!crossWide a b || pair a b 3 6)

private def greedyScope : Scope :=
  let rows := [[atom 0,atom 1],[atom 1],[atom 8],left,right]
  let ls := WitnessBinary.alphabet rows
  (GuardImplicationTable.recordRows ls fun p => ls.filter fun q => greedyAllows p.1 q.1,rows)

theorem first_match_misses_a_compatible_group :
    WitnessDefault.solve greedyScope = none ∧
      guaranteed (greedyScope,anchor) = [atom 2,atom 3,atom 5,atom 6] ∧
      binary (greedyScope.1,activeRows (greedyScope,anchor)) = false ∧
      binary (greedyScope.1,safeRows (greedyScope,anchor)) = true ∧
      solve greedyScope = some true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

private def blockerLabel (n : Nat) : Nat :=
  if n == 2 || n == 5 then 0 else if n == 3 || n == 6 then 9 else 8

private def blockedPair (candidate narrow : Nat) : Bool :=
  candidate ≥ 2 && candidate < 8 && narrow == blockerLabel candidate

private def mixedAllows (repair : Bool) (a b : Nat) : Bool :=
  !(blockedPair a b || blockedPair b a) &&
    (!crossWide a b || pair a b 3 7 || (repair && pair a b 2 6))

private def mixedScope (repair : Bool) : Scope :=
  let rows := [[atom 0,atom 1],[atom 1],[atom 8,atom 9],[atom 8],left,right]
  let ls := WitnessBinary.alphabet rows
  (GuardImplicationTable.recordRows ls fun p => ls.filter fun q => mixedAllows repair p.1 q.1,rows)

theorem probe_keeps_mixed_defaults_and_alternates :
    guaranteed (mixedScope true,anchor) = [atom 2,atom 5] ∧
      possible (mixedScope true,anchor) = [atom 2,atom 3,atom 5,atom 6] ∧
      binary ((mixedScope true).1,activeRows (mixedScope true,anchor)) = false ∧
      binary ((mixedScope true).1,safeRows (mixedScope true,anchor)) = false ∧
      (prunedRows (mixedScope true,anchor)).drop 4 = [[atom 2,atom 3],[atom 5,atom 6]] ∧
      answers (mixedScope true,anchor) = some true ∧ WitnessDefault.solve (mixedScope true) = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem identical_probe_results_still_require_a_joint_binary_cover :
    possible (mixedScope false,anchor) = possible (mixedScope true,anchor) ∧
      answers (mixedScope false,anchor) = some false ∧
      answers (mixedScope true,anchor) = some true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem matched_mixed_instances_differ_in_satisfiability :
    WitnessSplit.Covered (mixedScope true).1 (mixedScope true).2 ∧
      ¬ WitnessSplit.Covered (mixedScope false).1 (mixedScope false).2 := by
  have checks := identical_probe_results_still_require_a_joint_binary_cover
  refine ⟨(answers_exact checks.2.2).mp rfl,?_⟩
  intro sat
  exact Bool.noConfusion ((answers_exact checks.2.1).mpr sat)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBranch
