import ResidualImplicationSyndromeScaffoldModNineSignedTriples
import ResidualImplicationSyndromeScaffoldModNinePairHullReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples.Replay

open Cslib.Logic.PL
open Barrier (Triple render)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1950000
set_option maxRecDepth 16500

def signedSource : List Triple := [(1,4,8),(2,5,8),(2,3,6),(0,3,4),(4,6,8),(1,2,3),(5,6,7)]

theorem signed_sat : (render signedSource).Satisfiable := by
  refine ⟨fun v => ([3,7,8] : List Nat).contains v,(boolean_exact _ _).mpr ?_⟩
  intro t used
  simp only [signedSource,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def withoutBridge : List Triple := PairHull.Replay.invisible.erase (0,10,11)

private theorem localCount : ∀ a b c : Bool,fromBool a+fromBool b+fromBool c = 1 →
    a.toNat+b.toNat+c.toNat = 1 := by decide +kernel

theorem dropBridge_exact : (render withoutBridge).Satisfiable ↔ (render PairHull.Replay.invisible).Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    have input := (boolean_exact withoutBridge a).mp ha
    have count (t : Triple) (used : t ∈ withoutBridge) :
        (a t.1).toNat + (a t.2.1).toNat + (a t.2.2).toNat = 1 := localCount _ _ _ (input t used)
    have r0 := count (0,2,7) (by decide)
    have r1 := count (0,4,9) (by decide)
    have r2 := count (0,6,8) (by decide)
    have r5 := count (2,4,6) (by decide)
    dsimp only at r0 r1 r2 r5
    have zero : a 0 = false := by
      have countZero : (a 0).toNat = 0 := by omega
      cases h : a 0 <;> simp_all
    let b := fun v : Nat => if v = 10 then !a 11 else a v
    refine ⟨b,(boolean_exact _ _).mpr ?_⟩
    intro t used
    simp only [PairHull.Replay.invisible,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [sumAt,Function.comp_def,b] using input (0,2,7) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (0,4,9) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (0,6,8) (by decide)
    · cases h : a 11 <;> simp [sumAt,b,zero,h,fromBool]
    · simpa [sumAt,Function.comp_def,b] using input (1,3,8) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (1,6,12) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (2,4,6) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (5,8,12) (by decide)
    · simpa [sumAt,Function.comp_def,b] using input (5,9,11) (by decide)
  · rintro ⟨a,ha⟩
    exact ⟨a,(boolean_exact _ _).mpr (fun t used =>
      (boolean_exact _ _).mp ha t (List.mem_of_mem_erase used))⟩

theorem withoutBridge_unsat : ¬ (render withoutBridge).Satisfiable :=
  fun h => PairHull.Replay.invisible_unsat (dropBridge_exact.mp h)

def verify : IO Unit := do
  let g := render PairHull.Replay.invisible
  let h := render PairHull.Replay.matched
  let j := render withoutBridge
  let t := render signedSource
  let some first := discover g | throw (IO.userError "missing UNSAT bank")
  let some second := discover h | throw (IO.userError "missing SAT bank")
  let some stripped := discover j | throw (IO.userError "missing stripped bank")
  let some signed := discover t | throw (IO.userError "missing signed bank")
  let expectedNeg := CommonQuotient.rows 3 4 false ++ CommonQuotient.rows 3 10 false
  let expectedPos := CommonQuotient.rows 3 5 false ++ CommonQuotient.rows 3 6 false
  let expectedSigned := CommonQuotient.rows 2 3 true ++ CommonQuotient.rows 2 8 true
  let signedEntries := signed.filter fun e => ([2,3,8] : List Nat).contains e.1
  let directPairEmpty := signedEntries.all fun x => signedEntries.all fun y => (PairHull.report x y).isEmpty
  let negCut := (contract first g).distinctVars.length
  let posCut := (contract second h).distinctVars.length
  let prevNeg := PairHull.decideCNF 0 0 g
  let prevPos := PairHull.decideCNF 0 0 h
  let nextNeg := decideCNF 0 0 g
  let nextPos := decideCNF 0 0 h
  let strippedVerdict := decideCNF 0 0 j
  if links first != expectedNeg || links second != expectedPos || negCut != 11 || posCut != 11 ||
      prevNeg.isSome || nextNeg != some false || nextPos != some true ||
      !(PairHull.hull stripped).isEmpty || !(links stripped).isEmpty || signedEntries.length != 3 ||
      !directPairEmpty || !(expectedSigned.all (links signed).contains) then
    throw (IO.userError s!"signed controls failed: {repr (links first,links second,negCut,posCut,prevNeg,prevPos,nextNeg,nextPos,links stripped,links signed)}")
  IO.println s!"UNSAT match: 3=4=10, names 13 -> {negCut}, old/new {repr (prevNeg,nextNeg)}"
  IO.println s!"SAT match: 3=5=6, names 13 -> {posCut}, old/new {repr (prevPos,nextPos)}"
  IO.println s!"Remove the (0,10,11) row: both learners emit no links; verdict {repr strippedVerdict}; UNSAT proved independently"
  IO.println s!"Sign control on raw CNF: x2 = not x3 = not x8, all three direct pair reports empty; old/new {repr (PairHull.decideCNF 0 0 t,decideCNF 0 0 t)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples.Replay
