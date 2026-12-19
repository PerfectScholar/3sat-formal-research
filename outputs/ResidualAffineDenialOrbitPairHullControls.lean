import ResidualAffineDenialOrbitCollectiveCoverSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open PeriodQuotient (Good)
open AffineRows (Equations)

set_option maxHeartbeats 9500000
set_option maxRecDepth 25000

def bank (ns : List Nat) (ws : List Word) : Table := (ns.map fun v => ⟨[v],false⟩,ws)
def leftOne : Table := bank [0,1] [[false,false]]
def leftTwo : Table := bank [0,1,2] [[false,true,false],[false,true,true],[true,true,false]]
def rightOne : Table := bank [0,5] [[true,false]]
def rightTwo (opposed : Bool) : Table :=
  bank [0,5,6] [[true,true,false],[opposed,true,true],[false,true,false]]
def independent : Table := bank [7,8] [[false,false]]
def family (opposed : Bool) : List Table := [leftOne,leftTwo,rightOne,rightTwo opposed,independent]
def point : CollectiveCover.Fiber := (([],(bank [3,4] []).1),[false,false])
def target : Table := (point.1.2,[point.2])

theorem separate_banks_silent :
    (family true ++ [rightTwo false]).map Partial.constraints = List.replicate 6 [] := by
  decide +kernel

theorem joint_hulls :
    hull (([],(leftOne,leftTwo)),[0,1,2]) = [⟨[0],true⟩] ∧
    hull (([],(rightOne,rightTwo true)),[0,5,6]) = [⟨[0],false⟩] ∧
    hull (([],(rightOne,rightTwo false)),[0,5,6]) = [⟨[0,5],false⟩] := by decide +kernel

private theorem live_fixtures : Good leftOne ∧ Good leftTwo ∧ Good rightOne ∧ Good (rightTwo true) := by
  simp [Good,bank,leftOne,leftTwo,rightOne,rightTwo,List.nodup_cons]

theorem conflicting_family_unsat : ¬ Survives (point,family true) := by
  rintro ⟨a,_,clear⟩
  have left : Models ([],(leftOne,leftTwo)) a :=
    ⟨by simp [AffineSystem.Holds],clear leftOne (by simp [family]),clear leftTwo (by simp [family])⟩
  have right : Models ([],(rightOne,rightTwo true)) a :=
    ⟨by simp [AffineSystem.Holds],clear rightOne (by simp [family]),clear (rightTwo true) (by simp [family])⟩
  have first := hull_sound (p := (([],(leftOne,leftTwo)),[0,1,2]))
    ⟨live_fixtures.1,live_fixtures.2.1⟩ (by decide) left
  have second := hull_sound (p := (([],(rightOne,rightTwo true)),[0,5,6]))
    ⟨live_fixtures.2.2.1,live_fixtures.2.2.2⟩ (by decide) right
  have on := (joint_hulls.1 ▸ first) ⟨[0],true⟩ (by simp)
  have off := (joint_hulls.2.1 ▸ second) ⟨[0],false⟩ (by simp)
  change a 0 + (0 : Bool) = true at on
  change a 0 + (0 : Bool) = false at off
  exact Bool.false_ne_true (off.symm.trans on)

theorem comparison_survives : Survives (point,family false) := by
  let a : Assignment := fun v => [0,5,6,7,8].contains v
  refine ⟨a,?_,?_⟩
  · simp [point,bank,CollectiveCover.conditioned,TwoKernels.leftRegion,TwoKernels.pinned,
      AffineSystem.Holds,AffineEquation.Holds,AffineDenialOrbit.rowWith,a]
  · intro t ht
    simp [family] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def raw (opposed : Bool) : CNF Nat :=
  (target :: family opposed).flatMap fun t =>
    t.2.map fun word => List.zipWith (fun e b => (e.vars.headD 0,!b)) t.1 word

#print axioms separate_banks_silent
#print axioms joint_hulls
#print axioms conflicting_family_unsat
#print axioms comparison_survives

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull.Controls
