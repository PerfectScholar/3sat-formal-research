import ResidualAffineDenialOrbitPairClosure
import ResidualAffineDenialOrbitSparseHullControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Controls

open SparseHull.Controls (fixture)

private def casesAt (x y : Nat) : List Feedback.Input :=
  [(false,false),(false,true),(true,false),(true,true)].map fun (b,c) =>
    (Feedback.bare [⟨[x],b⟩,⟨[y],c⟩],fixture)

/-- info: (none, 0) -/
#guard_msgs in
#eval let p : Feedback.Input := (Feedback.bare [],fixture)
  (run p,(close p).2.length)

/-- info: true -/
#guard_msgs in
#eval (casesAt 0 2).map PairHull.run == [none,some false,some false,none] &&
  (casesAt 0 2).map run == List.replicate 4 (some false)

/-- info: (none, none) -/
#guard_msgs in
#eval let branches := casesAt 0 1
  (run branches[1]!,run branches[3]!)

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Controls
