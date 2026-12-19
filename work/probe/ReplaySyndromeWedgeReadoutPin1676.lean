import ResidualLinearPacketSyndromeWedgeReadoutPinSolve
import ReplaySyndromeWedgeBinaryReadout1675

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineClauseLearning (pin)

set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def triple (rhs : Bool) : AffineClauseVolume.Query :=
  ([⟨[0,1,2],rhs⟩],[[(0,true)],[(1,true)],[(2,true)]])

theorem ternary_frontier_selects_zero : choose (triple false).1 = some 0 := by
  rfl

#guard splitJudge (triple false) == some false
#guard splitJudge (triple true) == some true

def cancellation : AffineRows.Equations :=
  [⟨[0,0],false⟩,⟨[1,1],false⟩,⟨[2,2],false⟩,⟨[3,3],false⟩,⟨[4,4],false⟩,
   ⟨[0,2,3,4],false⟩,⟨[1,2,3],false⟩]

theorem cancellation_ignores_common_support :
    choose ([⟨[0,2,3,4],false⟩,⟨[1,2,3],false⟩] : AffineRows.Equations) = none := by
  rfl

#guard (choose (Readout.board cancellation)).isNone

theorem cancellation_becomes_binary (b : Bool) :
    AffineWidthTwo.Equivalent (pin (1,b)::cancellation) [pin (1,b),⟨[2,3],b⟩,⟨[0,4],b⟩] := by
  intro a
  have group : a 0 + (a 2 + (a 3 + a 4)) = (a 0 + a 4) + (a 2 + a 3) := by ac_rfl
  have zero (x : Bool) : x + x = false := by cases x <;> rfl
  have cancel (p q r t : Bool) :
      (p = t ∧ r + q = false ∧ p + q = false) ↔ p = t ∧ q = t ∧ r = t := by
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  simp only [pin,cancellation,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,zero,group,true_and]
  exact cancel _ _ _ _

theorem direct_gives_entry {s : State} {b : Bool}
    (prior : CoverFour.judge (CoverFour.fastClose s) = none)
    (hit : direct (ComponentReadout.mixed (CoverFour.fastClose s)) = some b) :
    solve s = some b := by
  simp [solve,judge,mixedJudge,prior,hit]

private def report (s : State) : List (Nat × Option Nat) × Option Bool × Option Bool :=
  let closed := CoverFour.fastClose s
  let q := ComponentReadout.mixed closed
  let packets := Joint.packets q
  let info := packets.map fun p => (p.2.length,choose p.1)
  (info,CoverFour.judge closed,CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
    (packets.map packetJudge))

#eval report (BinaryReadout.Replay.ternaryWithPath 3 10)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin.Replay
