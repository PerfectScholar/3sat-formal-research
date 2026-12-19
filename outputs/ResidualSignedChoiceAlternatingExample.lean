import ResidualSignedChoiceAlternatingDiscovery

namespace CanonicalResidual.SignedChoice.Alternating

open Cslib.Logic.PL
open CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral (table)

def remaining : CNF Nat := ((List.range table.length).filter (fun i =>
  !(sameRowBad.map Prod.fst).contains i)).map (fun i => table.getD i [])

def lowSign (v : Nat) : Bool := (v == 1) || (v == 3) || (v == 4) || (v == 5) || (v == 8)

def highSign (v : Nat) : Bool := (v == 1) || (v == 5) || (v == 6) || (v == 8)

theorem remaining_exact : remaining =
    [[(2,false),(3,true),(7,false)],[(0,false),(5,false),(7,true)],[(1,false),(3,false),(8,false)]] := by
  decide +kernel

theorem single_cycle_unit : cycleFormula (fun _ : Nat => ()) lowSign highSign remaining = [[((),true)]] := by
  decide +kernel

theorem orientation_example (bit : Bool) :
    table.eval (chosenValue lowSign highSign (fun _ => bit)) = bit := by
  cases bit <;> decide +kernel

def secondBad : Reservation :=
  [(3,(0,true)),(0,(1,true)),(5,(2,false)),(1,(3,true)),(4,(4,true)),(7,(5,true)),
    (11,(6,true)),(2,(7,false)),(6,(8,true))]

def secondBadSign (v : Nat) : Bool :=
  (v == 0) || (v == 1) || (v == 3) || (v == 4) || (v == 5) || (v == 6) || (v == 8)

theorem second_bad_matching : Reserve table secondBad := by
  have scope : (secondBad.map (fun e => e.2.1)).toFinset = table.distinctVars.toFinset := by decide +kernel
  have rows : (secondBad.map Prod.fst).Nodup := by decide +kernel
  have vars : (secondBad.map (fun e => e.2.1)).Nodup := by decide +kernel
  have checks : secondBad.all (fun e => decide (e.1 < table.length) && (table.getD e.1 []).contains e.2) = true := by
    decide +kernel
  refine ⟨rows,vars,scope,fun e inside => ?_⟩
  have ⟨bound,offered⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks e inside)
  exact ⟨of_decide_eq_true bound,List.contains_iff_mem.mp offered⟩

theorem second_bad_comparison :
    secondBad ≠ sameRowBad ∧ (secondBad.map Prod.fst).toFinset = (sameRowBad.map Prod.fst).toFinset := by
  decide +kernel

theorem orientation_pair_fails (orient : Nat → Bool) :
    table.eval (chosenValue lowSign secondBadSign orient) = false := by
  have first : chosenValue lowSign secondBadSign orient 1 = true := by
    cases h : orient 1 <;> simp [chosenValue,h,lowSign,secondBadSign]
  have middle : chosenValue lowSign secondBadSign orient 3 = true := by
    cases h : orient 3 <;> simp [chosenValue,h,lowSign,secondBadSign]
  have last : chosenValue lowSign secondBadSign orient 8 = true := by
    cases h : orient 8 <;> simp [chosenValue,h,lowSign,secondBadSign]
  have present : [(1,false),(3,false),(8,false)] ∈ table := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro solved
  have impossible := (CNF.eval_eq_true_iff ..).mp solved _ present
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,first,middle,last] at impossible

theorem second_bad_empty_clause : [] ∈ cycleFormula (fun _ : Nat => ()) lowSign secondBadSign remaining := by
  decide +kernel

private def indexedRow (i : Nat) : Clause (Fin 9) :=
  (table.getD i []).map (fun l => (⟨l.1 % 9,Nat.mod_lt _ (by decide)⟩,l.2))

private def reservedPosition (reservation : Reservation) (v : Fin 9) : Nat :=
  ((reservation.map Prod.fst).getD v.val 0)

private def replayPair (high : Reservation) (highValue : Nat → Bool) : CNF (Fin 9) × Nat :=
  compilePair (List.finRange 9) (reservedPosition sameRowBad) (reservedPosition high)
    (lowSign ∘ Fin.val) (highValue ∘ Fin.val) indexedRow (List.range table.length)

theorem discovered_cycle_unit : (replayPair sameRowGood highSign).1 = [[(3,true)]] := by
  decide +kernel

theorem discovered_cycle_failure : (replayPair secondBad secondBadSign).1 = [[(0,false)],[]] := by
  decide +kernel

end CanonicalResidual.SignedChoice.Alternating
