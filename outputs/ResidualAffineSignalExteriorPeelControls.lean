import ResidualAffineSignalExteriorPeel

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Controls

open Cslib.Logic.PL
open FreeProjection (Formula)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites attempt)

set_option maxRecDepth 10000
set_option maxHeartbeats 3800000

def gate (thirdExterior : Bool) : State :=
  ([⟨[0,1,2],false⟩],
    [[(0,false),(10,true)],[(1,false),((if thirdExterior then 12 else 10),true)],[(2,true),(11,true)]])

def sample (thirdExterior : Bool) : Formula :=
  [[([0,1],false),([3],true)],
   [([1,2],false),((if thirdExterior then [5] else [3]),true)],
   [([0,2],true),([4],true)]]

theorem matched_footprints :
    (sites (gate false).1).map (fun b => (ports (gate false) b).length) = [2] ∧
    (sites (gate true).1).map (fun b => (ports (gate true) b).length) = [3] := by decide +kernel

theorem inner_scan_refuses : attempt 1 4 (gate false) = none := by decide +kernel

theorem two_exterior_solves : solve 1 (gate false) = some true := by decide +kernel

theorem three_exterior_fixed : step 1 (gate true) = gate true ∧ solve 1 (gate true) = none := by
  decide +kernel

private def exteriorBits (x y : Bool) : Nat → Bool := fun v =>
  if v = 10 then x else if v = 11 then y else false

theorem collects_cross_constraints (x y : Bool) :
    (close 1 (gate false)).2.eval (exteriorBits x y) = (x || y) := by
  cases x <;> cases y <;> decide +kernel

def twoStage (blocked : Bool) : State :=
  ((gate false).1 ++ [⟨[10,11,12],false⟩],
    (gate false).2 ++ if blocked then [[(10,false)],[(11,false)]] else [])

theorem two_stage_removes_both :
    (step 1 (twoStage false)).1.length = 1 ∧ (close 1 (twoStage false)).1 = [] := by decide +kernel

theorem two_stage_answers :
    solve 1 (twoStage false) = some true ∧ solve 1 (twoStage true) = some false := by decide +kernel

theorem signal_input_replayed :
    solveSignals 1 (sample false) = some true ∧ solveSignals 1 (sample true) = none := by
  decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Controls
