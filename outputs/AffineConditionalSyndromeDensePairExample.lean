import AffineConditionalSyndromeDensePairNative

/-! Compare periods of the two factors with the period of their sum and test the strict threshold. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.DensePair

open Cslib Cslib.BitString

def triangle : Options := [[false, false], [true, false], [false, true]]

def opposite : Bits := [true, true]

def fixture : List Pair := [(triangle, triangle)]

theorem triangle_periods (a b : Bool) :
    (triangle.all fun v => triangle.contains (listXor 2 [v, [a, b]])) = true ↔
      a = false ∧ b = false := by
  cases a <;> cases b <;> decide +kernel

theorem triangle_cut_overflows : run 1 opposite (unpack fixture) = none := by
  decide +kernel

theorem triangle_absorbed : accepts opposite fixture = some true := by
  decide +kernel

theorem triangle_sum_full (a b : Bool) :
    accepts [a, b] fixture = some true := by
  cases a <;> cases b <;> decide +kernel

def thin : Pair := ([[false, false], [true, false]], [[false, false], [false, true]])

theorem thin_strict_bound_rejects : dense 2 thin = false ∧ accepts opposite [thin] = none := by
  decide +kernel

theorem thin_sum_full (a b : Bool) :
    run 4 [a, b] (unpack [thin]) = some true := by
  cases a <;> cases b <;> decide +kernel

theorem absorbed_can_reject :
    accepts opposite [([[false, false]], [[false, false]])] = some false := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.DensePair
