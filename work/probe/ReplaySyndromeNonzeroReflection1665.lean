import ResidualLinearPacketSyndromeNonzeroReflection
import ReplaySyndromePositiveTarget1664

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open NonzeroReflection

def a : Bits := [true,false]
def b : Bits := [false,true]
def zeroTwo : Bits := [false,false]
def reflectedTriple : Options := reflectRow 2 [zeroTwo,a,b]

theorem restriction_examples :
    reflectedTriple = [[true,true],b,a] ∧
      restrictRow zeroTwo [] reflectedTriple = [] ∧
      restrictRow zeroTwo [[a]] reflectedTriple = [a] ∧
      restrictRow zeroTwo [[a,b]] reflectedTriple = reflectedTriple := by
  decide +kernel

#eval
  let q := reflect (Closure.closed positiveSample)
  let first := q.2.headD []
  (q.1,first,restrictRow q.1 q.2.tail first,
    [restrictRow zeroTwo [] reflectedTriple,restrictRow zeroTwo [[a]] reflectedTriple,
      restrictRow zeroTwo [[a,b]] reflectedTriple].map List.length)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay
