import ResidualImplicationSyndromeScaffoldModNineProjection
import ResidualImplicationSyndromeScaffoldModNineReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open ModNineDense (E F)

set_option maxHeartbeats 2800000
set_option maxRecDepth 17500

def newPins : List Triple :=
  [(0,1,7),(0,2,8),(0,4,5),(1,3,7),(1,5,6),(2,6,7),(3,5,7),(6,7,8)]

theorem newPins_sat : (render newPins).Satisfiable := by
  refine ⟨fun v => v == 0 || v == 3 || v == 6,(boolean_exact _ _).mpr ?_⟩
  intro t ht
  simp only [newPins,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def projectedClash : List Triple :=
  [(0,1,6),(0,2,5),(0,3,5),(0,4,7),(1,2,3),(1,4,5),(1,5,7)]

def nineWitness (v : Nat) : E := ([8,2,4,4,1,7,0,1] : List E).getD v 0

theorem clash_has_nine_model : Models9 projectedClash nineWitness := by
  intro t ht
  simp only [projectedClash,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem clash_compatible9 : compatible9 projectedClash = true :=
  (compatible9_exact _).mpr ⟨_,clash_has_nine_model⟩

private def holdsWord (q : ModThreeDense.Input) (a : List F) : Bool :=
  q.rows.all fun r => ModThreeDense.dot r.coeffs a == r.rhs

def verify : IO Unit := do
  let partialLift := Nine.Replay.partialLift
  let seed := (columns partialLift).map Nine.Replay.unliftable
  let some liftable := ModNineDense.Projection.project (compile9 partialLift)
    | throw (IO.userError "The 7-row SAT control should have liftable residues")
  let oldSeed := holdsWord (compile partialLift) seed
  let newSeed := holdsWord liftable seed
  let f := render newPins
  let some before := Differences.learn f | throw (IO.userError "Missing original signatures")
  let some after := learn f | throw (IO.userError "Missing projected signatures")
  let gained := after.filter fun l => !before.contains l
  let g := render projectedClash
  let some initial := Differences.learn g | throw (IO.userError "Missing conflict control signatures")
  let some improved := learn g | throw (IO.userError "Missing conflict control lifted signatures")
  let online := decideCNF 0 0 g
  let expected : Clause Nat := [(4,false),(7,false)]
  if !oldSeed || newSeed || gained.length != 2 || !expected.all gained.contains ||
      !compatible9 projectedClash || Differences.clash initial || !Differences.clash improved ||
      online != some false then
    throw (IO.userError s!"Projection controls: {repr (oldSeed,newSeed,before,after,gained,initial,improved,online)}")
  IO.println s!"Prescribed mod-3 solution accepted before/after projection: {repr (oldSeed,newSeed)}"
  IO.println s!"SAT pins before/after: {before.length} -> {after.length}; new pins: {repr gained}"
  IO.println s!"Mod-9 consistency / old unit clash / projected unit clash / verdict: {repr
    (compatible9 projectedClash,Differences.clash initial,Differences.clash improved,online)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Replay
