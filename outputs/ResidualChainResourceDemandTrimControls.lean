import ResidualChainResourceDemandTrimNative
import ResidualChainResourceHardnessControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim.Controls

open Cslib.Logic.PL
open Hardness (ticket)

set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

theorem signed_pair_resolved :
    inspect (Hardness.encode (Hardness.Controls.source true)) = some true ∧
    inspect (Hardness.encode (Hardness.Controls.source false)) = some false := by
  decide +kernel

def overlapping (sign : Bool) : CNF Nat :=
  [[(0,true),(2,true)],[(1,true),(2,sign)],[(0,true),(1,true),(3,true)],[(0,false)]]

def target : List Nat := [ticket (3,true),ticket (1,true),ticket (0,true)]

def left : List Nat := [ticket (2,true),ticket (0,true)]

def right (sign : Bool) : List Nat := [ticket (2,sign),ticket (1,true)]

def pinned : List Nat := [ticket (0,false)]

theorem joint_removes_incomparable :
    (shorter (demands (Hardness.encode (overlapping false))) target).all
      (fun r => !(r.all fun x => target.contains x)) = true ∧
    twoCheck (collisionTable (Hardness.encode (overlapping false))) target left (right false) = true ∧
    trimmed (Hardness.encode (overlapping false)) = [left,right false,pinned] := by
  decide +kernel

theorem joint_recovers_matching :
    Lifting.inspect (Hardness.encode (overlapping false)) = none ∧
      inspect (Hardness.encode (overlapping false)) = some true := by
  decide +kernel

theorem flip_blocks_pruning :
    !(twoCheck (collisionTable (Hardness.encode (overlapping true))) target left (right true)) = true ∧
    trimmed (Hardness.encode (overlapping true)) = [left,right true,target,pinned] ∧
    inspect (Hardness.encode (overlapping true)) = none := by
  decide +kernel

def pairModel (x : Nat) : Bool := x == ticket (2,true) || x == ticket (0,false)

theorem flip_has_countermodel :
    (collisionTable (Hardness.encode (overlapping true))).eval pairModel = true ∧
    (positiveRows [left,right true,pinned]).eval pairModel = true ∧
    (positiveRows [target]).eval pairModel = false := by
  decide +kernel

def cascadeTable : CNF Nat := [[(2,false),(3,false)],[(0,false),(5,false)]]

def cascadeBase : Demands := [[0,2],[1,3],[4,5]]

def cascadeRows : Demands := cascadeBase ++ [[0,1,6],[1,4,6,7]]

theorem cascade_uses_removed_witness :
    discharge cascadeTable cascadeRows [1,4,6,7] = true ∧
    discharge cascadeTable cascadeBase [1,4,6,7] = false ∧
    trim cascadeTable cascadeRows = cascadeBase := by
  decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim.Controls
