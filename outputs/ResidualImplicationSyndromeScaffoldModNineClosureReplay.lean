import ResidualImplicationSyndromeScaffoldModNineClosure

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open ModNineDense (E)

set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

def positive : List Triple := [(0,1,4),(0,4,5),(1,3,5),(2,3,4)]

theorem positive_sat : (render positive).Satisfiable := by
  refine ⟨fun v => v == 0 || v == 3,(boolean_exact _ _).mpr ?_⟩
  intro t ht
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide +kernel

def negative : List Triple := [(0,1,3),(0,2,4),(0,5,6),(2,3,6),(3,4,6)]

def modularWitness (v : Nat) : E := ([6,1,2,3,2,8,5] : List E).getD v 0

theorem negative_has_mod9_model : Models9 negative modularWitness := by
  intro t ht
  simp only [negative,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem negative_compatible9 : compatible9 negative = true :=
  (compatible9_exact _).mpr ⟨_,negative_has_mod9_model⟩

def verify : IO Unit := do
  let satCNF := render positive
  let unsatCNF := render negative
  let some p := prepare satCNF
    | throw (IO.userError "The SAT fixture has no assembled projection")
  let some q := prepare unsatCNF
    | throw (IO.userError "The UNSAT fixture has no assembled projection")
  let some (true,first) := step p (some (true,[]))
    | throw (IO.userError "The SAT fixture produced no first round")
  let some (true,second) := step p (some (true,first))
    | throw (IO.userError "The SAT fixture produced no second round")
  let settled := close p
  let some (true,before) := step q (some (true,[]))
    | throw (IO.userError "The UNSAT fixture stopped before its second scan")
  let after := scan q before
  let affineReject := (ModThreeDense.Signatures.prepare (restrict q before)).isNone
  let verdict := decideCNF 0 0 unsatCNF
  if first.length != 5 || first.contains (4,false) || second.length != 6 ||
      !second.contains (4,false) || settled != some (false,second) ||
      !compatible9 negative || Differences.clash before || before.length != 7 ||
      after.isSome || !affineReject || (close q).isSome || verdict != some false then
    throw (IO.userError s!"Closure replays failed: {repr (first,second,settled,before,after,affineReject,verdict)}")
  IO.println s!"SAT fixture: round 1/round 2/fixed point pin counts {first.length}/{second.length}/{second.length}"
  IO.println s!"New SAT unit in round 2: {repr (second.filter fun l => !first.contains l)}"
  IO.println s!"UNSAT fixture: mod-9 consistent, {before.length} nonconflicting first-round pins, reimposed affine system inconsistent: {repr affineReject}, verdict {repr verdict}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.Replay
