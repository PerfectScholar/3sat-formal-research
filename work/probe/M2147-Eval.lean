import ResidualAffineDenialOrbitSparseHullControls
import ResidualAffineDenialOrbitCollectiveCoverSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull.Controls

private def originalPair : PairHull.Input := ([],(fixture[0]!,fixture[1]!))

private def fixedPair : PairHull.Input :=
  (TwoKernels.pinned originalPair.2.1.1 (originalPair.2.1.2.headD []),originalPair.2)

private def lightPair (p : PairHull.Input) : Bool := light (pairCap p) (pairData p)

/-- info: (true, true, false, false) -/
#guard_msgs in
#eval (lightPair originalPair, decidePair originalPair, lightPair fixedPair, decidePair fixedPair)

/-- info: (0, none) -/
#guard_msgs in
#eval let input : Feedback.Input := (Feedback.bare [],fixture)
  ((PairHull.learned input).length,PairHull.run input)

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull.Controls
