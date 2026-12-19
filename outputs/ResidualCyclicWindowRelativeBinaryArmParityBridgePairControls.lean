
import ResidualCyclicWindowRelativeBinaryArmParityBridgePairSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def bridges (different : Bool) : Rows := [⟨[0,2],false⟩,⟨[1,3],different⟩]

def twoLinks (different : Bool) : State :=
  (bridges different,
    [[(0,true),(1,true)],[(0,false),(1,false)],[(2,true),(3,true)],[(2,false),(3,false)]])

def redundant (different : Bool) : Rows :=
  bridges different ++ [⟨[0,1,2,3],different⟩]

def redundancyCase (different : Bool) : State := (redundant different,(twoLinks different).2)

def independentThree : Rows := bridges false ++ [⟨[4,5],true⟩]

def rankThree : State := (independentThree,(twoLinks false).2)

theorem linked_sat : Satisfiable (twoLinks false) := by
  let a (v : Nat) := v == 0 || v == 2
  refine ⟨a,?_,by decide⟩
  intro e he
  simp only [twoLinks,bridges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem linked_unsat : ¬ Satisfiable (twoLinks true) := by
  rintro ⟨a,affine,ordinary⟩
  have b0 : a 0 = a 2 := by
    have row : a 0 + (a 2 + 0) = false := affine ⟨[0,2],false⟩ (by simp [twoLinks,bridges])
    cases h0 : a 0 <;> cases h2 : a 2 <;> simp_all
  have b1 : a 1 ≠ a 3 := by
    have row : a 1 + (a 3 + 0) = true := affine ⟨[1,3],true⟩ (by simp [twoLinks,bridges])
    cases h1 : a 1 <;> cases h3 : a 3 <;> simp_all
    exact Bool.false_ne_true (show false = true from row)
  have apart (x y : Nat) (a₁ : [(x,true),(y,true)] ∈ (twoLinks true).2)
      (a₂ : [(x,false),(y,false)] ∈ (twoLinks true).2) : a x ≠ a y := by
    have u := (CNF.eval_eq_true_iff ..).mp ordinary _ a₁
    have v := (CNF.eval_eq_true_iff ..).mp ordinary _ a₂
    cases hx : a x <;> cases hy : a y <;>
      simp [Clause.eval_cons,Literal.eval,hx,hy] at u v ⊢
  have left := apart 0 1 (by simp [twoLinks]) (by simp [twoLinks])
  have right := apart 2 3 (by simp [twoLinks]) (by simp [twoLinks])
  rw [b0] at left
  cases h : a 2 <;> simp [h] at left right
  · exact b1 (left.trans right.symm)
  · exact b1 (left.trans right.symm)

theorem redundant_rank_two (different : Bool) :
    (basis (strip (redundancyCase different) (redundant different)) (redundant different)).length = 2 := by
  cases different <;> decide +kernel

theorem rank_three_declined : pack (basis (strip rankThree independentThree) independentThree) = none := by
  decide +kernel

theorem one_row_never_separates (different : Bool) :
    ∀ e ∈ (Joint.normalized (twoLinks different)).1,
      Bridge.supportCount e (Joint.groups (Bridge.without (Joint.normalized (twoLinks different)) e)) < 2 := by
  intro e he
  have checked : ((Joint.normalized (twoLinks different)).1.all fun e =>
      decide (Bridge.supportCount e
        (Joint.groups (Bridge.without (Joint.normalized (twoLinks different)) e)) < 2)) = true := by
    cases different <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked e he)

#print axioms linked_sat
#print axioms linked_unsat
#print axioms redundant_rank_two
#print axioms rank_three_declined
#print axioms one_row_never_separates

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair.Controls
