import ResidualColourPaletteBoundaryGateWitnessBinaryProjection

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope Table)
open WitnessDefault (ChoiceRow wide)

set_option maxRecDepth 7500
set_option maxHeartbeats 1700000

private def atom (n : Nat) : Literal Nat := (n,true)
private def narrow : ChoiceRow := [atom 0,atom 1]
private def left : ChoiceRow := [atom 2,atom 3,atom 4]
private def right : ChoiceRow := [atom 5,atom 6,atom 7]
private def rows : CNF Nat := [narrow,left,right]

private def leftSide (n : Nat) : Bool := n ≥ 2 && n < 5
private def rightSide (n : Nat) : Bool := n ≥ 5 && n < 8

private def denies (repair : Bool) (a b : Nat) : Bool :=
  (a == 1 && leftSide b) || (!repair && a == 0 && rightSide b)

private def fixture (repair : Bool) : Scope :=
  let ls := WitnessBinary.alphabet rows
  (GuardImplicationTable.recordRows ls fun p => ls.filter fun q =>
    !(denies repair p.1 q.1 || denies repair q.1 p.1),rows)

private def expected (repair : Bool) : Table :=
  let ls := left ++ right
  GuardImplicationTable.recordRows ls fun p => ls.filter fun q => repair || leftSide p.1 == leftSide q.1

theorem prior_blocker_split_waits_on_both :
    WitnessBranch.solve (fixture false) = none ∧ WitnessBranch.solve (fixture true) = none := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem individual_probes_and_original_wide_pairs_agree :
    WitnessBranch.possible (fixture false,[]) = left ++ right ∧
    WitnessBranch.possible (fixture true,[]) = left ++ right ∧
    ((left ++ right).all fun p => (left ++ right).all fun q =>
      Support.allowedPair (fixture false).1 p q && Support.allowedPair (fixture true).1 p q) = true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem shared_oracle_projects_exact_cross_row_conflict :
    matrix (stage (fixture false)) = expected false ∧
      matrix (stage (fixture true)) = expected true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

private theorem base_open (repair : Bool) :
    (GuardImplicationTable.build (base (fixture repair))).1 = false := by
  cases repair <;> decide +kernel

theorem projected_entry_decides_both :
    solve (fixture false) = some false ∧ solve (fixture true) = some true := by
  have results := shared_oracle_projects_exact_cross_row_conflict
  constructor
  · change (if (GuardImplicationTable.build (base (fixture false))).1 then some false
      else WitnessTriple.solve (matrix (stage (fixture false)),wide rows)) = some false
    rw [ite_eq_right (Bool.eq_false_iff.mp (base_open false)),results.1]
    decide +kernel
  · change (if (GuardImplicationTable.build (base (fixture true))).1 then some false
      else WitnessTriple.solve (matrix (stage (fixture true)),wide rows)) = some true
    rw [ite_eq_right (Bool.eq_false_iff.mp (base_open true)),results.2]
    decide +kernel

theorem matched_cover_answers :
    ¬ WitnessSplit.Covered (fixture false).1 rows ∧ WitnessSplit.Covered (fixture true).1 rows := by
  constructor
  · intro sat
    exact Bool.noConfusion ((solve_exact projected_entry_decides_both.1).mpr sat)
  · exact (solve_exact projected_entry_decides_both.2).mp rfl

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection
