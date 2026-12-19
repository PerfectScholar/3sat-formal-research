import ResidualAffineCoverSlackPaddingControls

open CanonicalResidual.PhaseJoin
open AffineCoverSlackHull.Closure.Padding
open AffineCoverSlackHull.Closure.Padding.Controls
open AffineCoverSlackHull.Closure (solveReduced)

set_option maxHeartbeats 900000
set_option maxRecDepth 17000

/-- info: ([1, 2, 2, 2, 2, 2, 512, 8], [1, 2, 2, 2, 2, 2, 512, 2], none, none) -/
#guard_msgs in
#eval let p := query (padded 5 (positive 8))
      let n := query (padded 5 (negative 8))
      (AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets p),
       AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets n),
       solveReduced p,solveReduced n)

example (n : Nat) :
    AffineCoverSlackHull.Closure.run (query (padded 5 (positive n))) =
      solveReduced (query (padded 5 (positive n))) ∧
    AffineCoverSlackHull.Closure.run (query (padded 5 (negative n))) =
      solveReduced (query (padded 5 (negative n))) :=
  ⟨padding_run_eq _,padding_run_eq _⟩
