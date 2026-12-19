import AffineConditionalSyndromeForestDenseNative
import AffineConditionalSyndromeOverlapDenseExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.Logic.PL
open scoped BigOperators

def fiveClauses : CNF Nat :=
  [[(0,true),(1,true)],[(2,true),(3,true)],[(3,true),(4,true)],[(1,true),(2,true)],
   [(0,true),(3,true),(4,true)]]

def fiveState : Instance := RePair.close (RePair.staged fiveClauses)

theorem five_clauses_credit :
    let xs := normalized fiveState.1.length fiveState.2
    rankTotal xs = 11 ∧ expense xs = 2304 ∧ forestCredit xs = 448 ∧
      recognizesOverlap fiveState.1.length fiveState.2 = false ∧
      recognizesForest fiveState.1.length fiveState.2 = true := by
  decide +kernel

theorem five_clauses_without_table :
    probeOverlapCap 0 fiveClauses = none ∧ probeForestCap 0 fiveClauses = some true := by
  decide +kernel

def cycleWithClause : CNF Nat := cycleCNF ++ [[(0,true),(1,true),(2,true)]]

theorem cycle_with_clause_reaches_equality :
    let q := RePair.close (RePair.staged cycleWithClause)
    let xs := normalized q.1.length q.2
    expense xs = 2 ^ rankTotal xs + forestCredit xs ∧
      recognizesForest q.1.length q.2 = false := by
  decide +kernel

theorem affine_hole_still_fails :
    recognizesForest boundaryCase.1.length boundaryCase.2 = false := by
  decide +kernel

private def readEven (i : Fin 3) (sample : Bool × Bool) : Bool :=
  if i.val = 0 then sample.1 else if i.val = 1 then sample.2 else sample.1 != sample.2

private def evenBad (i : Fin 3) : Finset (Bool × Bool) :=
  (Finset.univ : Finset (Bool × Bool)).filter fun x => readEven i x = false

theorem even_pair_uniform (i j : Fin 3) (different : i ≠ j) (a b : Bool) :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun x => (readEven i x, readEven j x) = (a,b))).card = 1 := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (different rfl).elim | (cases a <;> cases b <;> decide +kernel)

theorem cyclic_subtraction_fails :
    (∑ i : Fin 3, (evenBad i).card) = 6 ∧
      ((evenBad 0 ∩ evenBad 1).card + (evenBad 1 ∩ evenBad 2).card +
        (evenBad 2 ∩ evenBad 0).card) = 3 ∧
      ((Finset.univ : Finset (Fin 3)).biUnion evenBad).card = 4 := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
