import ResidualCyclicWindowAffineDirectedCapacitySignedSolver
import ResidualCyclicWindowAffineDirectedCapacityRecoveryControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)

set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

def positive (vs : List Nat) : Clause Nat := vs.map fun v => (v,true)

private theorem positive_equation (vs : List Nat) : equation (positive vs) = ⟨vs,true⟩ := by
  have bits : ((positive vs).map fun l => !l.2).sum = false := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      change false + ((positive rest).map fun l => !l.2).sum = false
      rw [ih]
      rfl
  have names : (positive vs).map Prod.fst = vs := by simp [positive,List.map_map,Function.comp_def]
  change AffineEquation.mk ((positive vs).map Prod.fst)
    (true + ((positive vs).map fun l => !l.2).sum) = ⟨vs,true⟩
  rw [names,bits]
  rfl

theorem eligible_of_positive {f : CNF Nat} {e : Eqn} (h : Recovery.Eligible f e) :
    Eligible f e := by
  obtain ⟨nonempty,small,scope,ord,odd,mutex⟩ := h
  refine ⟨Recovery.bank_spec.mpr ⟨nonempty,small,scope,ord⟩,positive e.vars,?_,?_⟩
  · rw [positive_equation]
    cases e
    congr
    exact odd.symm
  · simpa [positive,exclusive,CapacityBranch.exclusive,List.all_map,Function.comp_def,Std.Sat.Literal.negate] using mutex

theorem cover_preserves_positive {s : State} (old : Recovery.covers s = true) : covers s = true := by
  obtain ⟨g,well,presents⟩ := (Recovery.covers_exact s).mp old
  exact (covers_exact s).mpr ⟨g,fun e used => eligible_of_positive (well e used),presents⟩

def evenRow : Eqn := ⟨[1,2,3],false⟩

def baseFrame : CNF Nat := [[(1,false),(2,false)],[(1,false),(3,true)]]

def frame (remove : Bool) : CNF Nat :=
  if remove then baseFrame else [(2,false),(3,true)] :: baseFrame

def homogeneous (remove : Bool) : State := ([evenRow],frame remove)

theorem homogeneous_sat (remove : Bool) : Satisfiable (homogeneous remove) := by
  cases remove
  all_goals exact ⟨fun _ => false,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem homogeneous_linked_eligible : Eligible (frame false) evenRow := by
  refine ⟨by decide +kernel,[(1,true),(2,true),(3,false)],by decide +kernel,by decide +kernel⟩

theorem homogeneous_removed_ineligible : ¬ Eligible (frame true) evenRow := by
  rintro ⟨_,r,eq,mutex⟩
  have labels : r.map Prod.fst = [1,2,3] := congrArg AffineEquation.vars eq
  have two : 2 ∈ r.map Prod.fst := by simp [labels]
  have three : 3 ∈ r.map Prod.fst := by simp [labels]
  obtain ⟨l,hl,nameL⟩ := List.mem_map.mp two
  obtain ⟨k,hk,nameK⟩ := List.mem_map.mp three
  have different : l ≠ k := by
    intro h
    have same : (2 : Nat) = 3 := nameL.symm.trans ((congrArg Prod.fst h).trans nameK)
    omega
  let a (v : Nat) := if v = 2 then l.2 else if v = 3 then k.2 else false
  have width : ∀ c ∈ frame true,c.length ≤ 2 := by
    have ok : (frame true).all AffineBinaryAbsorption.binary = true := by decide +kernel
    exact fun c hc => of_decide_eq_true (List.all_eq_true.mp ok c hc)
  have model : (frame true).eval a = true := by
    simp [frame,baseFrame,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,a]
  have onL : Literal.eval a l = true := by
    apply (Literal.eval_eq_true_iff ..).mpr
    simp [a,nameL]
  have onK : Literal.eval a k = true := by
    apply (Literal.eval_eq_true_iff ..).mpr
    simp [a,nameK]
  exact Bool.false_ne_true (((exclusive_iff width r).mp mutex l hl k hk different a model onL).symm.trans onK)

#print axioms cover_preserves_positive
#print axioms homogeneous_sat
#print axioms homogeneous_linked_eligible
#print axioms homogeneous_removed_ineligible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Controls
