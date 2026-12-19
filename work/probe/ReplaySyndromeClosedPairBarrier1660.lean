import AffineConditionalSyndromeClosedPairBarrier
import AffineConditionalSyndromeDemandPairMatchingNative

open BooleanWitnessAlgebra.Conditional.Syndrome
open PairInformationBarrier (noTarget yesTarget)
open ClosedPairBarrier (mixedAt)

def closedNo : Instance := PairClosure.asInstance (PairClosure.close (mixedAt noTarget))
def closedYes : Instance := PairClosure.asInstance (PairClosure.close (mixedAt yesTarget))

#eval (closedNo.2.length, (MixedMatching.exceptional closedNo).length,
  (closedNo.2.map List.length).eraseDups)

#eval (DemandPairs.accepts closedNo, DemandPairs.accepts closedYes,
  DemandPairs.solve closedNo, DemandPairs.solve closedYes)
