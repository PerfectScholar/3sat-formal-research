import ResidualColourPaletteBoundaryGateWitnessSeparator

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator

open Cslib.Logic.PL

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private def probeRow : Clause Nat := [(0,true),(3,true),(6,true)]

private def opposedRows (n : Nat) : CNF Nat :=
  [[(n,true),(n+1,true),(n+2,true)],[(n,false),(n+1,false),(n+2,false)]]

private def leavesRows : CNF Nat := opposedRows 0 ++ opposedRows 3 ++ opposedRows 6

private def star : CNF Nat := probeRow :: leavesRows

private def starScope : Support.Scope :=
  ((Support.setup star).1.1,WitnessSplit.trim (Support.setup star).1)

private theorem star_shape : starScope.2 = star := by decide +kernel

theorem articulation_control :
    (WitnessSplit.components starScope).length = 1 ∧ (sides (starScope,probeRow)).length = 3 ∧
    (sides (starScope,probeRow)).all (fun g => g.length == 2) = true := by
  decide +kernel

theorem star_signature_count :
    ((sides (starScope,probeRow)).map (fun g => (keys ((starScope.1,probeRow),g)).length)).sum = 6 := by
  decide +kernel

private theorem star_separator_reply : test (starScope,probeRow) = some true := by
  decide +kernel

theorem connected_bank_control : runBank [star] = some true := by
  have boardLive : (WitnessSplit.prepare star).1 = false := by decide +kernel
  have path : sweep starScope = some true := by
    change (starScope.2.findSome? fun c => test (starScope,c)) = some true
    rw [star_shape]
    change ((probeRow :: leavesRows).findSome? fun c => test (starScope,c)) = some true
    rw [List.findSome?_cons,star_separator_reply]
  have done : attempt (WitnessSplit.prepare star) = some true := by
    unfold attempt
    rw [boardLive]
    exact path
  change (attempt (WitnessSplit.prepare star)).orElse (fun _ => WitnessSplit.runBank [star]) = some true
  simp only [done,Option.orElse_some]

private def pivot : Clause Nat := [(0,true),(1,true),(2,true)]

private def sample (s : Bool) : CNF Nat := [[(0,false),(1,s),(3,true)]]

private def sideInput (s : Bool) : Side :=
  (((Support.setup (pivot :: sample s)).1.1,pivot),sample s)

theorem matched_signatures :
    (keys (sideInput false)).length = 3 ∧ (keys (sideInput true)).length = 2 ∧
    readAnswer (memo (sideInput true),pinned (((sideInput true).1.1,(1,true)),sample true)) =
    readAnswer (memo (sideInput true),pinned (((sideInput true).1.1,(2,true)),sample true)) := by
  decide +kernel

private def branchRoot : Clause Nat := [(0,true),(1,true)]
private def branchBody : CNF Nat := [[(0,false),(2,true),(3,true)],[(1,false),(4,true),(5,true)]]
private def blockedTable : Support.Table :=
  (Support.setup ([[(0,false),(2,false)],[(0,false),(3,false)],[(1,false),(4,false)],[(1,false),(5,false)]]
    ++ branchRoot :: branchBody)).1.1

theorem blocked_phases_control : splitAnswer ((blockedTable,branchRoot),branchBody.map (fun c => [c])) =
    some false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator
