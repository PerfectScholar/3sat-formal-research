import ResidualLinearPacketSyndromeWedgeReadoutPairSolve
import ReplaySyndromeWedgeReadoutPin1676

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def overlap : AffineRows.Equations :=
  [⟨[0,2,3,4],false⟩,⟨[1,2,3],false⟩]

theorem overlap_uses_pair : choose overlap = some (2,3) := rfl

#guard (ReadoutPin.choose (Readout.board ReadoutPin.Replay.cancellation)).isNone
#guard (choose (Readout.board ReadoutPin.Replay.cancellation)).isSome

def query (y z : Bool) : AffineClauseVolume.Query :=
  (overlap,[[(0,true)],[(1,y)],[(2,true)],[(3,z)],[(4,z)]])

#guard splitJudge (query false true) == some true
#guard splitJudge (query true false) == some true
#guard splitJudge (query true true) == some false
#guard fastTwo (branchCNF (query true false) (2,3) true)
#guard !fastTwo (branchCNF (query true false) (2,3) false)

def five : AffineRows.Equations := [⟨[0,1,2,3,4],false⟩]

theorem five_blocks_direct_pair : ¬ ∃ p, Safe five p := by
  have nodup : ∀ e ∈ five, 2 < e.vars.length → e.vars.Nodup := by
    intro e he _
    have same : e = ⟨[0,1,2,3,4],false⟩ := by simpa [five] using he
    subst e
    decide
  have wide : ¬ AffineWidthTwo.Narrow five := by
    intro h
    let e : AffineRows.Eqn := ⟨[0,1,2,3,4],false⟩
    have blocked := h e (by simp [five,e])
    exact (by decide : ¬ 5 ≤ 2) blocked
  intro possible
  have h := (choose_complete nodup wide).mpr possible
  simp [show choose five = none by rfl] at h

def connected (n : Nat) : State :=
  ([⟨[1,3,4,5],false⟩,⟨[0,2,3,4],false⟩],[],
    (List.range n).map (fun i => (0,i+1,i+2)))

private def report (s : State) :
    List (List (List Nat) × Option Nat × Option Pair) × Option Bool × Option Bool × Option Bool :=
  let closed := CoverFour.fastClose s
  let q := ComponentReadout.mixed closed
  let packets := Joint.packets q
  let profile := packets.map fun p => (p.1.map (·.vars),ReadoutPin.choose p.1,choose p.1)
  (profile,CoverFour.judge closed,ReadoutPin.direct q,direct q)

#eval report (connected 8)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair.Replay
