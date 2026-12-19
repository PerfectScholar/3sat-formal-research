import ReplayLocalPrimeProjection1601

open CanonicalResidual.LocalClauseRepair
open PrimeProjection.Tests (mixedFormula)

#eval
  let result := PrimeProjection.step mixedFormula
  (mixedFormula.length, result.length, BinaryProjection.bits mixedFormula,
    BinaryProjection.bits result, result)

