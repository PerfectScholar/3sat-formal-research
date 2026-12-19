import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableControls
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisFormula

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.WitnessIntersectionPreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Borrowed.Controls (ban)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def indices : List Nat := [0,1,2]

def atom (n : Nat) : Lit := (n,true)

def witnessRow (i : Nat) : Clause Nat := [atom (10+2*i),atom (11+2*i)]

def central (i : Nat) : Plan :=
  (([atom 0,atom 1,atom 2],atom 0),((atom (10+2*i),atom 1),(atom (11+2*i),atom 2)))

def peer (j : Nat) : Plan :=
  (([atom (20+3*j),atom (21+3*j),atom (22+3*j)],atom (20+3*j)),
   ((atom (30+2*j),atom (21+3*j)),(atom (31+2*j),atom (22+3*j))))

def frame : CNF Nat := indices.flatMap fun j =>
  [ban 1 (21+3*j),ban (30+2*j) 1] ++ indices.flatMap fun i =>
    [ban (10+2*i) (21+3*j)] ++
      (if i == j then [] else [ban (10+2*i) (30+2*j)])

def view : PinOracle := (GuardImplicationTable.build frame,atom 99)

def peerTargets : CNF Nat := target (central 0) :: indices.map (fun i => target (peer i))

def accepted (i j : Nat) : Bool := Reachable.together view (central i) (peer j)

theorem local_moves_are_legal :
    (indices.flatMap (fun i => [central i,peer i])).all (fun q =>
      [q.2.1,q.2.2].all fun m =>
        (remaining (target q) (dropped q)).contains m.2 &&
          Cached.stable view peerTargets (target q) (dropped q) m) = true := by decide +kernel

theorem peer_moves_coexist :
    indices.all (fun i => indices.all fun j => Reachable.together view (peer i) (peer j)) = true := by
  decide +kernel

theorem matrix :
    indices.map (fun i => indices.map (accepted i)) =
      [[false,true,true],[true,false,true],[true,true,false]] := by decide +kernel

theorem every_pair_has_a_witness :
    indices.all (fun j => indices.all fun k =>
      indices.any (fun i => accepted i j && accepted i k)) = true := by decide +kernel

theorem all_three_have_no_witness :
    indices.any (fun i => indices.all (accepted i)) = false := by decide +kernel

#print axioms local_moves_are_legal
#print axioms peer_moves_coexist
#print axioms matrix
#print axioms every_pair_has_a_witness
#print axioms all_three_have_no_witness

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.WitnessIntersectionPreflight
