import ResidualScopeGuardWitnessPropagationEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope.Examples

open Cslib.Logic.PL Cslib.Complexity

def combined (b : Bool) : CNF Nat :=
  [[(1,false)],[(2,true),(0,false),(1,true)],[(2,false),(0,false),(1,true)],
   [(3,true),(4,true),(0,true)],[(3,false),(4,true),(0,true)],[(3,true),(4,false),(0,true)]] ++
  if b then [] else [[(3,false),(4,false),(0,true)]]

def combinedBoard (b : Bool) : Board := (combined b).map (part [0,1])

theorem shared_head_without_empty_guard (b : Bool) :
    compile (combined b,[0,1]) = some (combinedBoard b) ∧
    tests (combinedBoard b) [(0,true),(1,false)] = [[(2,true)],[(2,false)]] ∧
    (lowerRules (clean (combinedBoard b))).contains [(0,true),(1,false)] = true := by
  cases b <;> decide +kernel

theorem combined_opposite (b : Bool) :
    Obligations.project (combined b,[0,1]) = none ∧
    (bounds (clean (combinedBoard b))).1 = (bounds (clean (combinedBoard b))).2 ∧
    run (combined b,[0,1]) = some b := by
  cases b <;> decide +kernel

def pureControl : CNF Nat := [[(9,true),(0,false)],[(2,true),(0,true)],[(2,false),(0,true)]]

theorem exterior_sweep_changes_decision :
    let cs := pureControl.map (part [0])
    decideBounds (bounds cs) = none ∧ (clean cs).length = 2 ∧ run (pureControl,[0]) = some true := by
  decide +kernel

def gap (b : Bool) : CNF Nat :=
  [[(2,true),(0,false)],[(2,false),(1,false)],[(3,true),(0,true)],
    [(3,false),((if b then 1 else 0),true)],[(3,true),((if b then 0 else 1),true)],[(3,false),(1,true)]]

def gapBoard (b : Bool) : Board := (gap b).map (part [0,1])

theorem same_envelopes_decline :
    bounds (clean (gapBoard true)) = bounds (clean (gapBoard false)) ∧
    run (gap true,[0,1]) = none ∧ run (gap false,[0,1]) = none := by
  decide +kernel

theorem gap_opposite (b : Bool) : (gap b).Satisfiable ↔ b = true := by
  have wide : short (gap b) = true := by cases b <;> decide +kernel
  have answer : TwoSAT.solve (gap b) = b := by cases b <;> decide +kernel
  have exactTwo := (TwoSAT.solve_eq_true_iff (gap b)).trans (and_iff_right (short_iff.mp wide))
  exact exactTwo.symm.trans (by rw [answer])

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope.Examples
