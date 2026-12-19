import ResidualIncidenceSaturatedRelativeRoundsNative

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds.Controls

open Cslib.Logic.PL
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace (earlyResidual)

set_option maxHeartbeats 1650000
set_option maxRecDepth 14000

private def secondBlock : CNF Nat :=
  [[(2,false),(3,false),(4,true)],[(2,false),(3,true),(4,true)],
   [(2,true),(3,false),(4,true)],[(2,true),(3,true),(4,false)],
   [(4,true),(5,false)],[(5,true),(4,false)]]

def cascade (expose : Bool) : CNF Nat :=
  [[(0,false),(1,false),(2,true)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,!expose)]] ++ secondBlock

private def afterFirst (expose : Bool) : CNF Nat :=
  normalize (if expose then secondBlock else secondBlock ++ [[(2,true)]])

theorem early_pass_keeps_cascades (expose : Bool) :
    earlyResidual (cascade expose) = (cascade expose).relabel (·+4) := by
  cases expose <;> decide +kernel

theorem first_round_cascades (expose : Bool) : run (cascade expose) 1 = (afterFirst expose,false) := by
  cases expose <;> decide +kernel

theorem second_pair_exposed :
    IncidenceAutarky.same (cascade true) 2 3 = false ∧
      IncidenceAutarky.same (run (cascade true) 1).1 2 3 = true := by
  rw [first_round_cascades true]
  decide +kernel

theorem successive_eliminations :
    (run (cascade true) 1).1.distinctVars.length = 4 ∧
      (run (cascade true) 2).1.distinctVars.length = 2 := by
  have next : run (cascade true) 2 = advance (run (cascade true) 1) := by
    simp only [run,Function.iterate_succ_apply']
  rw [next,first_round_cascades true]
  decide +kernel

theorem one_sign_halts_after_first :
    run (cascade false) 2 = (afterFirst false,true) := by
  have next : run (cascade false) 2 = advance (run (cascade false) 1) := by
    simp only [run,Function.iterate_succ_apply']
  rw [next,first_round_cascades false]
  decide +kernel

end CanonicalResidual.IncidenceSaturated.Relative.Rounds.Controls
