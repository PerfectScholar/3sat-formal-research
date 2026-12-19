import ResidualColourPaletteBoundaryGateWitnessClosure

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope Table)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

private def core : CNF Nat := [[(0,false),(1,false)],[(1,true),(2,true)],[(4,false),(3,false)]]
private def early : Clause Nat := [(0,true),(2,true),(3,true)]
private def later : Clause Nat := [(4,true),(2,true),(5,true)]
private def input : CNF Nat := core ++ [early,later]
private def firstPass : CNF Nat := core ++ [[(2,true),(3,true)],later]
private def secondPass : CNF Nat := core ++ [[(2,true),(3,true)],[(2,true),(5,true)]]

theorem two_rounds_are_needed :
    step input = firstPass ∧ ¬ WitnessBinary.fits firstPass ∧
    step firstPass = secondPass ∧ WitnessBinary.fits secondPass := by
  decide +kernel

theorem two_round_closure_succeeds : decideFormula input = some true := by
  have rounds : step^[2] input = secondPass := by
    rw [Function.iterate_succ_apply,Function.iterate_one,two_rounds_are_needed.1,
      two_rounds_are_needed.2.2.1]
  have fixed : step (step^[2] input) = step^[2] input := by
    rw [rounds]
    decide +kernel
  have within : 2 ≤ bits input := by decide +kernel
  rw [decideFormula,close_of_iterate within fixed,rounds]
  decide +kernel

private def tied : Clause Nat := [(0,true),(1,true),(2,true)]
private def tieCore : CNF Nat := [[(0,false),(1,true)],[(1,false),(0,true)]]
private def tieInput : CNF Nat := tieCore ++ [tied]
private def witness (n : Nat) : Bool := n ≤ 1

theorem two_removals_cannot_be_batched :
    droppable (GuardImplicationTable.build tieCore,tied) (0,true) = true ∧
    droppable (GuardImplicationTable.build tieCore,tied) (1,true) = true ∧
    tieInput.eval witness = true ∧
    (tieCore ++ [[(2,true)]] : CNF Nat).eval witness = false := by
  decide +kernel

private def offers : Clause Nat :=
  [(0,true),(1,true),(2,true),(3,true),(4,true)]

private def bans (repair : Bool) : List (Nat × Nat) :=
  [(0,1),(1,0),(4,2),(2,4)] ++ if repair then [] else [(4,3),(3,4)]

private def table (repair : Bool) : Table :=
  GuardImplicationTable.recordRows offers fun p =>
    offers.filter fun q => !(bans repair).contains (p.1,q.1)

private def exampleScope (repair : Bool) : Scope :=
  (table repair,[[(1,true),(2,true)],[(4,true)],early])

private theorem local_after_first (repair : Bool) :
    close (WitnessBinary.formula (exampleScope repair)) =
      step (WitnessBinary.formula (exampleScope repair)) := by
  have bound : 1 ≤ bits (WitnessBinary.formula (exampleScope repair)) := by
    cases repair <;> decide +kernel
  let f := WitnessBinary.formula (exampleScope repair)
  have fixed : step (step^[1] f) = step^[1] f := by
    rw [Function.iterate_one]
    cases repair <;> decide +kernel
  simpa only [Function.iterate_one] using close_of_iterate bound fixed

theorem repaired_pair_changes_verdict :
    WitnessBinary.decideLocal (exampleScope false) = none ∧
    decideLocal (exampleScope false) = some false ∧
    decideLocal (exampleScope true) = some true := by
  have eligible : ∀ repair,WitnessBinary.fits (exampleScope repair).2 = false := by
    intro repair
    cases repair <;> decide +kernel
  unfold decideLocal decideFormula
  simp only [eligible,Bool.false_eq_true,ite_false,local_after_first]
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessClosure
