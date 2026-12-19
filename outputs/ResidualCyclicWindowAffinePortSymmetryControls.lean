import ResidualCyclicWindowAffinePortSymmetryRepair
import ResidualCyclicWindowAffineRegionalFeedbackControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

def cycle : CNF Nat :=
  [[(20,false),(21,true)],[(21,false),(22,true)],[(22,false),(20,true)]]

theorem cycle_models (a : Nat → Bool) :
    cycle.eval a = true ↔ a 20 = a 21 ∧ a 21 = a 22 := by
  cases h₂₀ : a 20 <;> cases h₂₁ : a 21 <;> cases h₂₂ : a 22 <;>
    simp [cycle,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₂₀,h₂₁,h₂₂]

private theorem cycle_binary : ∀ r ∈ cycle,r.length ≤ 2 := by
  intro r hr
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem implicit_flip : (board cycle).Holds (fun _ => true) := by
  apply (board_exact cycle_binary _).mpr
  intro a good
  obtain ⟨left,right⟩ := (cycle_models a).mp good
  apply (cycle_models _).mpr
  exact ⟨congrArg (true + ·) left,congrArg (true + ·) right⟩

theorem single_flip_invalid : ¬ (board cycle).Holds (fun v => v == 20) := by
  intro shift
  have symm := (board_exact cycle_binary _).mp shift
  have off := symm (fun _ => false) ((cycle_models _).mpr ⟨rfl,rfl⟩)
  exact Bool.false_ne_true ((cycle_models _).mp off).1.symm

def oneWay : State := ([],[[(30,true),(31,true)],[(30,false),(31,true)]])

private theorem oneWay_binary : ∀ r ∈ oneWay.2,r.length ≤ 2 := by
  intro r hr
  simp only [oneWay,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem oneWay_safe :
    ∀ a,(oneWay.2.eval a = true) → ∃ b,b 30 = true ∧ oneWay.2.eval b = true := by
  intro a good
  have y : a 31 = true := by
    cases hx : a 30 <;> cases hy : a 31 <;>
      simp_all [oneWay,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  let b (v : Nat) := if v == 30 then true else a v
  exact ⟨b,rfl,by simp [oneWay,b,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,y]⟩

theorem oneWay_no_translation : Repair.movable oneWay (30,true) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨m,_,symm,turn⟩ := (Repair.movable_exact oneWay_binary (30,true)).mp yes
  let a (v : Nat) := v == 31 && m 31
  have base : (Repair.retained oneWay.2 (30,true)).eval a = true := by
    rfl
  have hit := symm a base
  change (show CNF Nat from [[(30,false),(31,true)]]).eval (translate m a) = true at hit
  have at30 : translate m a 30 = true := by simp [translate,a,turn,Bool.add_eq_xor]
  have at31 : translate m a 31 = false := by simp [translate,a,Bool.add_eq_xor]
  simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,at30,at31] at hit

#print axioms implicit_flip
#print axioms single_flip_invalid
#print axioms oneWay_safe
#print axioms oneWay_no_translation

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Controls
