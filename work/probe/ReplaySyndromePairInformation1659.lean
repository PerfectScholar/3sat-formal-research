import AffineConditionalSyndromePairInformationBarrier
import AffineConditionalSyndromeDemandPairMatchingNative

open BooleanWitnessAlgebra.Conditional.Syndrome
open PairInformationBarrier

#eval ((matchingSubtotals noTarget).length, (matchingSubtotals yesTarget).length)

#eval (DemandPairs.accepts noCase, DemandPairs.accepts yesCase,
  DemandPairs.solve noCase, DemandPairs.solve yesCase)
