import AffineConditionalSyndromeQuotientNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient

def zero3 : Bits := [false, false, false]
def first3 : Bits := [true, false, false]
def second3 : Bits := [false, true, false]
def third3 : Bits := [false, false, true]
def plane3 : Options := [zero3, first3, second3]

def thin3 : DensePair.Pair := ([zero3, first3], [zero3, second3])

def mixedFixture : Mixed := ([true, true, true], [thin3, (plane3, plane3)], [[third3]])

theorem mixed_retains_thin :
    selected 3 mixedFixture.2.1 = [(plane3, plane3)] ∧
      residual 3 mixedFixture.2.1 mixedFixture.2.2 = [thin3.1, thin3.2, [third3]] := by
  decide +kernel

theorem mixed_collapses_thin :
    prepare mixedFixture = (third3, [[zero3], [zero3], [third3]]) := by
  decide +kernel

theorem mixed_cap_recovery :
    run 1 mixedFixture.1 (DensePair.unpack mixedFixture.2.1 ++ mixedFixture.2.2) = none ∧
      solve 1 mixedFixture = some true := by
  decide +kernel

theorem mixed_negative :
    solve 1 (third3, mixedFixture.2.1, []) = some false ∧
      solve 1 (zero3, mixedFixture.2.1, [[]]) = some false := by
  decide +kernel

def sharedDirection : Bits := [true, true]
def leftOptions : Options := [[false, false], [true, false]]
def rightOptions : Options := [[false, false], [false, true]]

theorem quotient_can_widen_cut :
    (advance [false, false] [[false, false]] leftOptions [rightOptions]).length = 1 ∧
      (let p := build 2 [sharedDirection]
       (advance [false, false] [[false, false]] (projectBlock 2 p leftOptions)
         [projectBlock 2 p rightOptions]).length) = 2 := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient
