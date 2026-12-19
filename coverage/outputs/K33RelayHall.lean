
import K33Relay
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.Coverage.K33.Relay

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit

def input : Input := ClassRelaxation.labeled rewritten

theorem below_deficit : measure input 2 = none := by decide +native

theorem at_deficit : measure input 3 = some 3 := by decide +native

private def coloring (v : Nat) : Bool :=
  if v < 9 then v % 3 == 0 else v % 3 == 1

private theorem coloring_valid : formula.eval coloring = true := by decide +kernel

theorem hall_answer : HallProbe.solve 3 input = some true := by
  have actual : HallProbe.solve 3 input = some (HallProbe.search input 3) := by
    simp only [HallProbe.solve,at_deficit,Option.map_some]
  have yes : HasTransversal input.1 := relay_exact.mpr ⟨coloring,coloring_valid⟩
  exact actual.trans (congrArg some ((HallProbe.solve_exact relay_shape actual).mpr yes))

theorem core_answer : HallProbe.Induced.solveTrim 3 input = some true := by
  have shape : Shape input := relay_shape
  rw [HallProbe.Induced.solveTrim_same shape 3,← HallProbe.solve_same shape 3]
  exact hall_answer

theorem no_answer_below_deficit : HallProbe.solve 2 input = none := by
  simp only [HallProbe.solve,below_deficit,Option.map_none]

end CanonicalResidual.Coverage.K33.Relay

#print axioms CanonicalResidual.Coverage.K33.Relay.core_answer

