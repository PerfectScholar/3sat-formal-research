import ResidualColourPaletteBoundaryGateWitnessBinaryCascade

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Table Scope)
open WitnessDefault (ChoiceRow thin)

set_option maxRecDepth 7500
set_option maxHeartbeats 1700000

private def atom (n : Nat) : Literal Nat := (n,true)
private def first : ChoiceRow := [atom 1,atom 2,atom 3]
private def second : ChoiceRow := [atom 4,atom 5,atom 6]
private def third : ChoiceRow := [atom 7,atom 8,atom 9]
private def rows : CNF Nat := [[atom 0],first,second,third]
private def middle : CNF Nat := [first,second,third]
private def lastTwo : CNF Nat := [second,third]

private def denies (repair : Bool) (a b : Nat) : Bool :=
  (a == 0 && b == 3) ||
  ((a == 1 || a == 2) && b == 6) ||
  ((a == 4 || a == 5) && (b == 9 || (!repair && (b == 7 || b == 8))))

private def permitted (repair : Bool) (p q : Literal Nat) : Bool :=
  !(denies repair p.1 q.1 || denies repair q.1 p.1)

private def frame (repair : Bool) (rs : CNF Nat) (ls : ChoiceRow) : Scope :=
  let catalog := WitnessBinary.alphabet rows
  (GuardImplicationTable.recordRows catalog fun p =>
    catalog.filter fun q => ls.contains p && ls.contains q && permitted repair p q,rs)

private def input (repair : Bool) : Scope := frame repair rows (WitnessBinary.alphabet rows)
private def afterFirst (repair : Bool) : Scope :=
  frame repair middle [atom 1,atom 2,atom 4,atom 5,atom 6,atom 7,atom 8,atom 9]
private def afterSecond (repair : Bool) : Scope :=
  frame repair lastTwo [atom 4,atom 5,atom 7,atom 8,atom 9]
private def afterThird (repair : Bool) : Scope :=
  frame repair [third] (if repair then [atom 7,atom 8] else [])
private def afterFourth : Scope := frame true [] []

private theorem step_one (repair : Bool) :
    tick (some (input repair)) = some (afterFirst repair) := by
  cases repair <;> decide +kernel

private theorem step_two (repair : Bool) :
    tick (some (afterFirst repair)) = some (afterSecond repair) := by
  cases repair <;> decide +kernel

private theorem step_three (repair : Bool) :
    tick (some (afterSecond repair)) = some (afterThird repair) := by
  cases repair <;> decide +kernel

private theorem step_four_yes : tick (some (afterThird true)) = some afterFourth := by decide +kernel
private theorem step_four_no : tick (some (afterThird false)) = none := by decide +kernel
private theorem last_is_fixed : tick (some afterFourth) = some afterFourth := by decide +kernel

theorem projections_unlock_new_binary_rows_in_order :
    (∀ r : Bool,(tick^[1] (some (input r))).map (fun s => thin (compact s).2) = some [[atom 1,atom 2]]) ∧
    (∀ r : Bool,(tick^[2] (some (input r))).map (fun s => thin (compact s).2) = some [[atom 4,atom 5]]) ∧
    (tick^[3] (some (input true))).map (fun s => thin (compact s).2) = some [[atom 7,atom 8]] ∧
    (tick^[3] (some (input false))).map (fun s => thin (compact s).2) = some [[]] := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r
    rw [Function.iterate_one,step_one]
    cases r <;> decide +kernel
  · intro r
    change (tick (tick (some (input r)))).map _ = _
    rw [step_one,step_two]
    cases r <;> decide +kernel
  · change (tick (tick (tick (some (input true))))).map _ = _
    rw [step_one,step_two,step_three]
    decide +kernel
  · change (tick (tick (tick (some (input false))))).map _ = _
    rw [step_one,step_two,step_three]
    decide +kernel

theorem four_round_matched_closure :
    settle (input true) = some afterFourth ∧ settle (input false) = none := by
  have yes : settle (input true) =
      tick (tick (tick (tick (tick (some (input true)))))) := rfl
  have no : settle (input false) =
      tick (tick (tick (tick (tick (some (input false)))))) := rfl
  constructor
  · rw [yes,step_one,step_two,step_three,step_four_yes,last_is_fixed]
  · rw [no,step_one,step_two,step_three,step_four_no]
    rfl

theorem recursive_entry_decides_the_matched_pair :
    solve (input true) = some true ∧ solve (input false) = some false := by
  obtain ⟨yes,no⟩ := four_round_matched_closure
  constructor
  · rw [solve,yes,answer,Option.elim_some]
    decide +kernel
  · rw [solve,no]
    rfl

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessCascade
