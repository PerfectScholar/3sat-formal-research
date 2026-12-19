
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeOrientationNative
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeBoundaryControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

def matched (enabled : Bool) : State :=
  ([pin (left 0) true, pin (middle 0) true, pin (size 1+middle 0) enabled] ++ topology 1,
    board (size 1))

private theorem forced (enabled : Bool) (a : Nat → Bool) (valid : (matched enabled).1.Holds a) :
    (topology 1).Holds a :=
  fun e he => valid e (List.mem_append_right _ he)

theorem recognized_matched (enabled : Bool) : recognized (matched enabled) = true :=
  recognized_of_implication rfl (forced enabled)

private theorem pin_values {enabled : Bool} {a : Nat → Bool} (valid : (matched enabled).1.Holds a) :
    a (left 0) = true ∧ a (middle 0) = true ∧ a (size 1+middle 0) = enabled := by
  have all : AffineSystem.Holds [pin (left 0) true, pin (middle 0) true, pin (size 1+middle 0) enabled] a :=
    fun e he => valid e (List.mem_append_left _ he)
  exact ⟨(pin_exact ..).mp (all _ (by simp)),(pin_exact ..).mp (all _ (by simp)),
    (pin_exact ..).mp (all _ (by simp))⟩

theorem false_orientation_unsat (enabled : Bool) : ¬ Satisfiable (reduced 1 false (matched enabled).1) := by
  intro model
  obtain ⟨a,valid,boardOn,phase⟩ := (reduced_sat false (forced enabled)).mp model
  have cnf := (board_in_orientation (forced enabled a valid) phase).mp boardOn
  have relevant := (formula_exact 1 false a).mp cnf |>.2 0 (by decide)
  obtain ⟨leftOn,middleOn,_⟩ := pin_values valid
  exact Bool.noConfusion ((relevant.1 leftOn).symm.trans (relevant.2.2 middleOn))

theorem pinned_false_unsat : ¬ Satisfiable (matched false) := by
  rintro ⟨a,valid,yes⟩
  obtain ⟨_,middleOn,no⟩ := pin_values valid
  have on := (board_exact (size 1) a).mp yes _ (guard_lt (show 0 < 1 by decide)).2.2 middleOn
  exact Bool.noConfusion (no.symm.trans on)

theorem true_orientation_sat : Satisfiable (reduced 1 true (matched true).1) := by
  let a (v : Nat) := ([2,4,5,7,9] : List Nat).contains v
  have wires : (topology 1).Holds a := by
    refine (topology_exact 1 a).mpr ⟨by decide,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    decide
  have pins : AffineSystem.Holds [pin (left 0) true, pin (middle 0) true, pin (size 1+middle 0) true] a := by
    simp only [AffineSystem.Holds,List.forall_mem_cons,pin_exact]
    exact ⟨by decide,by decide,by decide,fun _ h => (List.not_mem_nil h).elim⟩
  have valid : (matched true).1.Holds a := (holds_append ..).mpr ⟨pins,wires⟩
  have ordinary : (formula 1 true).eval a = true := by decide
  have phase : a (size 1) = true := by decide
  exact (reduced_sat true (forced true)).mpr ⟨a,valid,
    (board_in_orientation wires phase).mpr ordinary,phase⟩

theorem pinned_true_sat : Satisfiable (matched true) := by
  obtain ⟨a,h,yes,_⟩ := (reduced_sat true (forced true)).mp true_orientation_sat
  exact ⟨a,h,yes⟩

theorem previous_factorization_declines (enabled : Bool) : Boundary.recover (matched enabled) = none := by
  cases status : Boundary.recover (matched enabled) with
  | none => rfl
  | some out =>
    obtain ⟨n,shape,_,equiv⟩ := Boundary.recover_spec status
    have canonical : Boundary.header (matched enabled) = 1 := Boundary.header_eq rfl
    have nn : n = 1 := (Boundary.header_eq shape).symm.trans canonical
    subst n
    let ext (v : Nat) := v == left 0 || v == middle 0 || (v == right 0 && enabled)
    let a := rebuild 1 ext
    have pins : AffineSystem.Holds [pin (left 0) true, pin (middle 0) true, pin (size 1+middle 0) enabled] a := by
      simp only [AffineSystem.Holds,List.forall_mem_cons,pin_exact]
      cases enabled <;>
        exact ⟨by decide,by decide,by decide,fun _ h => (List.not_mem_nil h).elim⟩
    have valid : (matched enabled).1.Holds a :=
      (holds_append ..).mpr ⟨pins,rebuild_topology 1 ext⟩
    have got := ((holds_append ..).mp ((equiv a).mp valid)).2
    have silent : (quiet 1).Holds a := ((holds_append ..).mp got).1
    have clash := (quiet_exact 1 a).mp silent |>.2.2 0 (by decide)
    exact (Bool.noConfusion (clash.symm.trans (pin_values valid).2.1))


theorem previous_target_pin_sat : Satisfiable Boundary.Controls.additionalTargetPin := by
  let a (v : Nat) := ([3,6,8,11,14,17,19,21] : List Nat).contains v
  have graph : (topology 3).Holds a := by
    refine (topology_exact 3 a).mpr ⟨by decide,?_⟩
    intro i hi
    have only : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases only with rfl | rfl | rfl <;> decide
  have fixed : (quiet 3).Holds a := by
    refine (quiet_exact 3 a).mpr ⟨by decide,by decide,?_⟩
    intro i hi
    have only : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases only with rfl | rfl | rfl <;> decide
  have outer : (TwoEdgePaths.Controls.fixture false).Holds a := by
    intro e he
    simp only [TwoEdgePaths.Controls.fixture,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have scrambled := (Boundary.Controls.scrambled_affine false a).mpr
    ((holds_append ..).mpr ⟨outer,(holds_append ..).mpr ⟨fixed,graph⟩⟩)
  have valid : Boundary.Controls.additionalTargetPin.1.Holds a := by
    intro e he
    rcases List.mem_cons.mp he with rfl | base
    · decide
    · exact scrambled e base
  have ordinary : (formula 3 true).eval a = true := by decide
  have phase : a (size 3) = true := by decide
  exact ⟨a,valid,(board_in_orientation graph phase).mpr ordinary⟩

def noTopology : State := ([],board (size 1))

#eval (recognized (matched false),recognized (matched true),attempt 0 noTopology)

#eval let s := Boundary.Controls.additionalTargetPin
  ((Boundary.recover s).isSome,recognized s)

#print axioms recognized_matched
#print axioms false_orientation_unsat
#print axioms pinned_false_unsat
#print axioms true_orientation_sat
#print axioms previous_factorization_declines
#print axioms previous_target_pin_sat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Controls
