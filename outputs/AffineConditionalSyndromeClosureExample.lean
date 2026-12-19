import AffineConditionalSyndromeClosureNative
import AffineConditionalSyndromeQuotientExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure

open SpanQuotient (Mixed zero3 first3 second3 third3)

def seed : DensePair.Pair := ([zero3, first3], [zero3, first3])

def linkFirst : DensePair.Pair := ([zero3], [zero3, first3, second3])

def linkSecond : DensePair.Pair := ([zero3], [zero3, second3, third3])

def chain : Mixed := ([true, true, true], [linkFirst, linkSecond, seed], [])

private def stages (i : Nat) : Mixed := (step^[i]) (regularize chain)

theorem chain_retests :
    (SpanQuotient.selected 3 (stages 0).2.1).length = 1 ∧
    (SpanQuotient.selected 3 (stages 1).2.1).length = 1 ∧
    (SpanQuotient.selected 3 (stages 2).2.1).length = 1 ∧
    (stages 1).2.1.length = 2 ∧ (stages 2).2.1.length = 1 ∧ (stages 3).2.1 = [] := by
  decide +kernel

theorem links_really_have_holes :
    run 4 [true, true, false] (DensePair.unpack [linkFirst]) = some false ∧
    run 4 [false, true, true] (DensePair.unpack [linkSecond]) = some false := by
  decide +kernel

theorem chain_cap_recovery :
    SpanQuotient.solve 1 chain = none ∧ solve 1 chain = some true := by
  decide +kernel

theorem chain_closed_exactly : close chain = (zero3, [], []) := by
  decide +kernel

def stuck : Mixed :=
  (zero3, [([zero3, first3, second3], [zero3, first3, third3])], [])

theorem fixed_point_can_exhaust_cap :
    quiet (regularize stuck) = true ∧ close stuck = regularize stuck ∧
      solve 1 stuck = none ∧ solve 2 stuck = some true := by
  decide +kernel

theorem closure_keeps_empty_block :
    solve 1 (chain.1, chain.2.1, [[]]) = some false := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure
