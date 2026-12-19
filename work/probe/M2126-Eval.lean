import ResidualAffineCoverPhaseBudgetControls

open CanonicalResidual.PhaseJoin
open AffineCoverPhaseBudget
open AffineCoverPhaseBudget.Controls

/-- info: ([1, 4, 4, 4, 4], 17, 25) -/
#guard_msgs in
#eval ((counts (packets (positiveCase 4))), demand (packets (positiveCase 4)), budget (positiveCase 4))
/-- info: ([1, 4, 4, 4, 4, 4, 4], 25, 49) -/
#guard_msgs in
#eval ((counts (packets (positiveCase 6))), demand (packets (positiveCase 6)), budget (positiveCase 6))
/-- info: ([1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 49, 169) -/
#guard_msgs in
#eval ((counts (packets (positiveCase 12))), demand (packets (positiveCase 12)), budget (positiveCase 12))
/-- info: (some true, some true, some true, some false) -/
#guard_msgs in
#eval (run (positiveCase 4),run (positiveCase 6),run (positiveCase 12),run negativeCase)
/-- info: ([1, 4294967296], 4, none) -/
#guard_msgs in
#eval (counts (packets wideCase), budget wideCase, run wideCase)
/-- info: (none, some true) -/
#guard_msgs in
#eval (solveWith 24 (packets (positiveCase 6)),solveWith 25 (packets (positiveCase 6)))
