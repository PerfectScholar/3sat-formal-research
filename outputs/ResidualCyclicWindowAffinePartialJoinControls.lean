import ResidualCyclicWindowAffinePartialJoinSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin.Controls

open Cslib.Logic.PL
open PhaseJoin
open AffineAbsorption (State)

set_option maxHeartbeats 11000000
set_option maxRecDepth 21000

def side (right extra : Bool) : List Nat :=
  (if right then [3,4,5,9,10,11,13] else [0,1,2,6,7,8,12]) ++
    (if extra then [if right then 15 else 14] else [])

def frame (x y z start d : Nat) : CNF Nat :=
  let a := start
  let b := start+1
  let c := start+2
  [[(a,true),(b,true)],[(b,true),(c,true)],[(x,true),(a,true)],[(x,true),(b,true)],[(x,true),(c,true)],
    [(y,false),(d,true)],[(y,false),(d,false)],[(x,true),(z,true)],[(y,false),(x,true)]]

def fixture (bad extra : Bool) : State :=
  ([⟨[0,3],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩,⟨[6,7,8],!bad⟩,⟨[9,10,11],true⟩] ++
    (if extra then [⟨[14,15],true⟩] else []),
    frame 0 1 2 6 12 ++ frame 4 3 5 9 13 ++
    (if extra then [[(0,false),(14,true)],[(4,false),(15,true)]] else []))

def trace (s : State) (g : List Nat) :
    List (Word × Option Bool × Option Bool × Option Bool) :=
  let p := prepare s g
  (agenda 4 p.2).map fun w => (w,leftReply 0 p w,rightReply 0 p w,atWord 0 p w)

def gateComplete (s : State) (g : List Nat) : Option Bool :=
  (ThreeBitBranch.axes s.1 g).map fun p => ExteriorGate.complete (ExteriorGate.report 0 s g p)

def counters (s : State) (g : List Nat) : Nat × Nat × Nat × Nat :=
  let rs := trace s g
  (rs.countP (·.2.1.isNone),rs.countP (·.2.2.1.isNone),
    rs.countP (·.2.2.2.isNone),rs.countP (·.2.2.2 == some true))


theorem no_units_and_gate_incomplete :
    ExteriorGate.unitEquations (fixture false false).2 = [] ∧
      gateComplete (fixture false false) (side false false) = some false ∧
      gateComplete (fixture false false) (side true false) = some false := by
  decide +kernel

theorem two_partial_reports_decisive :
    counters (fixture false false) (side false false) = (2,2,0,1) := by
  decide +kernel

theorem complementary_refutations :
    let p := prepare (fixture false false) (side false false)
    leftReply 0 p [false,false,true] = none ∧ rightReply 0 p [false,false,true] = some false ∧
      leftReply 0 p [false,true,false] = some false ∧ rightReply 0 p [false,true,false] = none := by
  decide +kernel

theorem automatic_sat : pick 3 0 (fixture false false) = some true := by
  decide +kernel

theorem automatic_unsat : pick 3 0 (fixture true false) = some false := by
  decide +kernel

theorem rank_four_required :
    let s := fixture false true
    let g := side false true
    (prepare s g).2.length = 4 ∧ offer 3 0 s g = none ∧ offer 4 0 s g = some true := by
  decide +kernel

#print axioms no_units_and_gate_incomplete
#print axioms two_partial_reports_decisive
#print axioms complementary_refutations
#print axioms automatic_sat
#print axioms automatic_unsat
#print axioms rank_four_required

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin.Controls
