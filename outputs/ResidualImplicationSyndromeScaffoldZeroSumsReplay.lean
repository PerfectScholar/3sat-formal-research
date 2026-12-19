import ResidualImplicationSyndromeScaffoldZeroSums

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums.Replay

open Cslib.Logic.PL
open Barrier (Triple render)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def fixture : List Triple :=
  [(0,2,7),(0,4,5),(1,3,5),(1,4,7),(2,5,6),(3,6,7)]

def good : CNF Nat := render fixture

def bad : CNF Nat :=
  good ++ [[(0,true),(1,true),(6,true)],[(0,false),(1,false),(6,false)]]

theorem good_sat : good.Satisfiable := by
  refine ⟨fun v => v == 2 || v == 3 || v == 4,(boolean_exact fixture _).mpr ?_⟩
  intro t ht
  simp only [fixture,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem zero_rejects_nae : ∀ x y z : Bool,
    fromBool x + fromBool y + fromBool z = 0 →
    (x || y || z) = true → (!x || !y || !z) = true → False := by decide +kernel

theorem bad_unsat : ¬ bad.Satisfiable := by
  rintro ⟨a,model⟩
  rw [bad,CNF.eval_append,Bool.and_eq_true] at model
  obtain ⟨goodModel,gate⟩ := model
  have rows := (boolean_exact fixture a).mp goodModel
  have b := rows (0,4,5) (by simp [fixture])
  have c := rows (1,3,5) (by simp [fixture])
  have d := rows (1,4,7) (by simp [fixture])
  have f := rows (3,6,7) (by simp [fixture])
  simp only [sumAt,Function.comp_apply] at b c d f
  have zero : fromBool (a 0) + fromBool (a 1) + fromBool (a 6) = 0 := by
    have combined : fromBool (a 0) + fromBool (a 1) + fromBool (a 6) - 3 * fromBool (a 1) = 0 := by
      linear_combination b - c - d + f
    simpa [show (3 : ModThreeDense.F) = 0 by decide +kernel] using combined
  have bits : (a 0 || a 1 || a 6) = true ∧ (!a 0 || !a 1 || !a 6) = true := by
    simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_assoc] using gate
  exact zero_rejects_nae _ _ _ zero bits.1 bits.2

private def pairFree (bank : List Entry) : Bool :=
  bank.all fun x => bank.all fun y => x.1 == y.1 || x.2.coeffs != y.2.coeffs

def verify : IO Unit := do
  let some goodBank := bankFor good
    | throw (IO.userError "Expected a modular solution on the positive control")
  let some badBank := bankFor bad
    | throw (IO.userError "Expected a modular solution on the contradictory ternary control")
  let goodContracted := contract goodBank good
  let badContracted := contract badBank bad
  let required : CNF Nat :=
    [[(0,false),(1,true)],[(0,false),(6,true)],[(2,false),(3,true)],[(2,false),(4,true)]]
  IO.println s!"Learned clauses: {repr (links goodBank)}"
  IO.println s!"SAT control: variables {good.distinctVars.length} -> {goodContracted.distinctVars.length}"
  IO.println s!"UNSAT control: variables {bad.distinctVars.length} -> {badContracted.distinctVars.length}"
  if !(units goodBank).isEmpty || !(units badBank).isEmpty ||
      !pairFree goodBank || !pairFree badBank ||
      !required.all (links goodBank).contains || !required.all (links badBank).contains ||
      goodContracted.distinctVars.length != 4 || badContracted.distinctVars.length != 4 ||
      !badContracted.contains [(0,true)] || !badContracted.contains [(0,false)] then
    throw (IO.userError "Zero-sum contraction controls failed")

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.ZeroSums.Replay
