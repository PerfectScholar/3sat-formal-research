import ResidualAdaptivePairRowQuotientEntry
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
set_option pp.deepTerms false
#reduce sorted [(2,true),(3,true),(4,true)]
#reduce canonical [(2,true),(3,true),(4,true)]
#eval canonical [(2,true),(3,true),(4,true)]
#reduce ([(2,true),(3,true),(4,true)] : List (Nat × Bool)).insertionSort (fun x y => key x ≤ key y)
