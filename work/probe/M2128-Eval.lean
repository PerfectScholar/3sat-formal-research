import ResidualAffineCoverSlackHullControls

open Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineCoverSlackHull
open AffineCoverSlackHull.Controls
open AffineClauseLearning (pin)

/-- info: ([1, 8192], [1, 8192], none, none, none, none) -/
#guard_msgs in
#eval let a := lifted true 10
      let b := lifted false 10
      (AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets a),
       AffineCoverPhaseBudget.counts (AffineCoverPhaseBudget.packets b),
       AffineCoverPhaseBudget.run a,AffineCoverPhaseBudget.run b,
       AffineCoverMultiplicity.run a,AffineCoverMultiplicity.run b)

/-- info: (1, 1, some true, some false) -/
#guard_msgs in
#eval let a := lifted true 10
      let b := lifted false 10
      (index a,index b,run a,run b)

/-- info: (1, true, true, false) -/
#guard_msgs in
#eval let rows := envelope 1 (lifted true 10)
      let row : AffineRows.Eqn := ⟨[0,1],true⟩
      (rows.length,XORSAT.solve (pin (0,false)::rows),XORSAT.solve (pin (0,true)::rows),
       XORSAT.solve (row::rows))
