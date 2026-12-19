import ResidualNonGrowingPivotPairModesRaw

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Replay

open Cslib.Logic.PL Cslib.Complexity
open TwoShared (Pair)

set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def positive (x y : Nat) : Pair := ((x,true),(y,true))

def cycle : Bank :=
  [(positive 0 1,positive 2 3),(positive 2 3,positive 4 5),(positive 4 5,positive 0 1)]

def star : Bank :=
  [(positive 6 7,positive 9 10),(positive 7 8,positive 9 10),(positive 6 8,positive 9 10)]

def conflict : Bank :=
  cycle ++ [(positive 4 5,positive 6 7),(positive 4 5,positive 7 8),(positive 4 5,positive 6 8)]

def mixed : Bank := cycle ++ star

private def mixedModel (v : Nat) : Bool := [0,2,4,9,10].contains v

def conflictWithRemainder : CNF Nat := encode conflict ++ [[(11,true)]]

def possibleWithRemainder : CNF Nat := encode cycle ++ [[(11,true)]]

def complemented : Bank :=
  [(positive 0 1,positive 2 3),(((0,false),(1,false)),positive 4 5)]

#eval (attemptCNF (encode cycle), attemptCNF (encode star), attemptCNF conflictWithRemainder,
  attemptCNF (encode mixed),attemptCNF possibleWithRemainder)

theorem pair_cycle_forces_split :
    oneMode cycle = true ∧ XORSAT.solve (fiber true cycle) = true ∧
      XORSAT.solve (fiber false cycle) = false ∧ attemptCNF (encode cycle) = some true := by
  decide +kernel

theorem literal_cycle_forces_equal :
    oneMode star = true ∧ XORSAT.solve (fiber true star) = false ∧
      XORSAT.solve (fiber false star) = true ∧ attemptCNF (encode star) = some true := by
  decide +kernel

theorem control_reuse_across_signs : oneMode complemented = true := by decide +kernel

theorem finds_conflict_in_subset :
    covered (encode (extract conflictWithRemainder)) conflictWithRemainder = false ∧
      attemptCNF conflictWithRemainder = some false := by
  decide +kernel

theorem conflict_unsatisfiable : ¬ conflictWithRemainder.Satisfiable := by
  intro yes
  exact Bool.noConfusion ((attemptCNF_exact finds_conflict_in_subset.2).mpr yes)

theorem outside_clauses_require_coverage : attemptCNF possibleWithRemainder = none := by
  decide +kernel

theorem mixed_counterexample :
    uniform mixed = false ∧ oneMode mixed = false ∧ attemptCNF (encode mixed) = none ∧
      (encode mixed).Satisfiable := by
  have miss : uniform mixed = false ∧ oneMode mixed = false ∧ attemptCNF (encode mixed) = none := by
    decide +kernel
  exact ⟨miss.1,miss.2.1,miss.2.2,⟨mixedModel,by decide +kernel⟩⟩

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Replay
