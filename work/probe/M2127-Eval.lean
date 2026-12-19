import ResidualAffineCoverMultiplicityControls

open CanonicalResidual.PhaseJoin
open AffineCoverMultiplicity
open AffineCoverMultiplicity.Controls

/-- info: (none, some true) -/
#guard_msgs in
#eval let q : AffineCoverLeaf.Query := ([],[wide 32])
      (AffineCoverPhaseBudget.run q,run q)

/-- info: ([1, 16777216], none, some true, true) -/
#guard_msgs in
#eval (AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets overlapping),
       AffineCoverPhaseBudget.run overlapping,run overlapping,decide (single overlapping ≥ scale overlapping))

/-- info: ([1, 1048576], none, 10, some false) -/
#guard_msgs in
#eval let q := dense 10
      (AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets q),
       AffineCoverPhaseBudget.run q, (single q)/(scale q),run q)

/-- info: (64, 96, 48, none, none) -/
#guard_msgs in
#eval (scale (ambiguous true),single (ambiguous true),double (ambiguous true),
       run (ambiguous true),run (ambiguous false))
