import ResidualAffineDenialOrbitPairEscapeControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape.Controls

open AffineClauseLearning (pin)
open SparseHull.Controls (fixture)

private def onePinPairs : List PairHull.Input :=
  (List.range 6).flatMap fun v =>
    [false,true].flatMap fun b =>
      fixture.flatMap fun left => fixture.map fun right => ([pin (v,b)],(left,right))

private def formerHullCalls (ps : List PairHull.Input) : Nat :=
  (ps.filter fun p => !SparseHull.light (SparseHull.pairCap p) (SparseHull.pairData p)).length

private def currentHullCalls (ps : List PairHull.Input) : Nat :=
  (ps.filter fun p => !PairClosure.skips p).length

/-- info: (1200, 312, 0) -/
#guard_msgs in
#eval (onePinPairs.length,formerHullCalls onePinPairs,currentHullCalls onePinPairs)

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape.Controls
