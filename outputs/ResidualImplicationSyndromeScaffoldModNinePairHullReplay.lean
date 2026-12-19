import ResidualImplicationSyndromeScaffoldModNinePairHull

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.Replay

open Cslib.Logic.PL
open Barrier (Triple render)

set_option maxHeartbeats 1950000
set_option maxRecDepth 16500

def equality : List Triple := [(0,1,2),(0,1,3)]

theorem equality_sat : (render equality).Satisfiable := by
  refine ⟨fun v => v == 0,(boolean_exact _ _).mpr ?_⟩
  intro t used
  simp only [equality,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> decide +kernel

def invisible : List Triple :=
  [(0,2,7),(0,4,9),(0,6,8),(0,10,11),(1,3,8),(1,6,12),(2,4,6),(5,8,12),(5,9,11)]

def matched : List Triple := invisible.set 7 (0,5,12)

theorem matched_sat : (render matched).Satisfiable := by
  refine ⟨fun v => ([2,8,9,10,12] : List Nat).contains v,(boolean_exact _ _).mpr ?_⟩
  intro t used
  simp only [matched,invisible,List.set,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def modularWitness (v : Nat) : ModNineDense.E :=
  ([1,1,1,0,0,1,0,8,0,0,0,0,0] : List ModNineDense.E).getD v 0

theorem invisible_has_mod9_model : Models9 invisible modularWitness := by
  intro t used
  simp only [invisible,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem exactCount : ∀ a b c : Bool, fromBool a + fromBool b + fromBool c = 1 →
    a.toNat + b.toNat + c.toNat = 1 := by decide +kernel

private theorem atMostOne (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide

theorem invisible_unsat : ¬ (render invisible).Satisfiable := by
  rintro ⟨a,model⟩
  have input := (boolean_exact invisible a).mp model
  have row (t : Triple) (used : t ∈ invisible) : (a t.1).toNat + (a t.2.1).toNat + (a t.2.2).toNat = 1 :=
    exactCount _ _ _ (input t used)
  have r0 := row (0,2,7) (by simp [invisible])
  have r1 := row (0,4,9) (by simp [invisible])
  have r2 := row (0,6,8) (by simp [invisible])
  have r3 := row (1,3,8) (by simp [invisible])
  have r4 := row (1,6,12) (by simp [invisible])
  have r5 := row (2,4,6) (by simp [invisible])
  have r6 := row (5,8,12) (by simp [invisible])
  have r7 := row (5,9,11) (by simp [invisible])
  dsimp only at r0 r1 r2 r3 r4 r5 r6 r7
  have zero : (a 0).toNat = 0 := by omega
  have bound := atMostOne (a 6)
  rcases (show (a 6).toNat = 0 ∨ (a 6).toNat = 1 by omega) with low | high <;> omega

def readsEveryPair (bank : List Differences.Entry) : Bool :=
  let names := bank.map Prod.fst
  names.length == 13 && (List.range 13).all names.contains &&
    bank.all fun x => bank.all fun y => x.1 == y.1 ||
      let im := image x.2 y.2
      entries3.all fun u => entries3.all fun v => im.contains (u,v)

def verify : IO Unit := do
  let f := render equality
  let g := render invisible
  let h := render matched
  let some b := discover f | throw (IO.userError "The equality fixture has no pair bank")
  let some c := discover g | throw (IO.userError "The invisible fixture has no pair bank")
  let some d := discover h | throw (IO.userError "The matched fixture has no pair bank")
  let reduced := contract b f
  let before := f.distinctVars.length
  let after := reduced.distinctVars.length
  let same := CanonicalResidual.ProjectionWidth.CommonQuotient.rows 2 3 false
  let newAnswer := decideCNF 0 0 f
  let remaining := decideCNF 0 0 g
  if Closure.learn f != some [] || !(same.all (hull b).contains) || before != 4 || after != 3 ||
      Closure.learn g != some [] || !readsEveryPair c || !(hull c).isEmpty ||
      Closure.learn h != some [] || !readsEveryPair d || !(hull d).isEmpty then
    throw (IO.userError s!"Pair-hull controls failed: {repr (Closure.learn f,hull b,before,after,Closure.learn g,hull c,Closure.learn h,hull d)}")
  IO.println s!"SAT fixture: no unary pins, equality 2=3, names {before} -> {after}, old/new entry {repr (Closure.decideCNF 0 0 f,newAnswer)}"
  IO.println s!"UNSAT fixture: no unary pins, all {c.length} names remain, every distinct pair attains nine field values, empty pair hull, old/new entry {repr (Closure.decideCNF 0 0 g,remaining)}"
  IO.println s!"Matched SAT fixture: one replaced triple, same 13 labels, no unary pins, every distinct pair attains nine field values, empty pair hull"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.Replay
