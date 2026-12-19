import ResidualJointBoundaryUnateFourPairSource
import ResidualJointBoundaryUnateFourPrivateControls

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

private abbrev a := UnateFour.Controls.a
private abbrev c := UnateFour.Controls.c
private abbrev d := UnateFour.Controls.d

def twoRows (x : Nat) (l r : Clause Nat) : CNF Nat :=
  [[(x,true)] ++ l,[(x,false)] ++ r]

def base : CNF Nat := twoRows 10 a c ++ twoRows 11 a d

def graft : CNF Nat := twoRows 12 [(0,true),(20,true)] [(21,true),(22,true)]

def overlapping : CNF Nat := base ++ graft

def pinnedOutside : CNF Nat := [[(4,false),(23,true),(24,false)]]

def conflicting : CNF Nat := base ++ pinnedOutside

def outputSize (f : CNF Nat) : Nat × Nat := (f.length,f.distinctVars.length)

theorem past_base_accepts : (PrivateSplits.reduce base).isSome = true := by decide +kernel

theorem both_anchors_reach_graft :
    (around (isolated (catalog overlapping)) (10,a,c)).length = 3 ∧
    (around (isolated (catalog overlapping)) (11,a,d)).length = 3 := by decide +kernel

theorem overlap_old_declines : PrivateSplits.reduce overlapping = none := by decide +kernel

theorem overlap_pair_recovers :
    outputSize overlapping = (6,12) ∧ (PairScan.reduce overlapping).map outputSize = some (5,11) := by decide +kernel

theorem outside_pivot_drops_viable_anchor :
    4 ∈ pivots (catalog conflicting) ∧
    10 ∈ pivots (catalog conflicting) ∧ 10 ∉ pivots (isolated (catalog conflicting)) ∧
    allowed (10,a,c) (11,a,d) = true := by decide +kernel

theorem pivot_old_declines : PrivateSplits.reduce conflicting = none := by decide +kernel

theorem pivot_pair_recovers :
    outputSize conflicting = (5,10) ∧ (PairScan.reduce conflicting).map outputSize = some (4,9) := by decide +kernel

theorem pivot_tail_is_kept :
    ((PairScan.reduce conflicting).map (fun f => f.any (· == [(4,false),(23,true),(24,false)]))) = some true := by
  decide +kernel

theorem adjacent_pivots_blocked :
    allowed (10,a,c) (4,[(10,false),(5,false)],[(23,true),(24,false)]) = false := by decide +kernel

theorem lone_packet_still_declines : PairScan.reduce graft = none := by decide +kernel

theorem existing_batch_keeps_larger_reduction :
    (preferBatch PrivateSplits.Controls.complete).map outputSize = some (8,16) ∧
    (PairScan.reduce PrivateSplits.Controls.complete).map outputSize = some (11,18) := by decide +kernel

theorem preferred_entry_recovers_both :
    (preferBatch overlapping).map outputSize = some (5,11) ∧
    (preferBatch conflicting).map outputSize = some (4,9) := by decide +kernel

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.Controls
