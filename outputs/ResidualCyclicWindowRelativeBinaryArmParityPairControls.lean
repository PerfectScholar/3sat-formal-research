import ResidualCyclicWindowRelativeBinaryArmParityPairRules
import ResidualCyclicWindowRelativeBinaryArmParityHubControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open ParityHub (normalized incompatible)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15500

def overlapRows (opposed : Bool) : Rows :=
  [pin 0 true,pin 1 false,pin 2 true,pin 3 true,⟨[4,5,6],false⟩,⟨[4,5,7],opposed⟩]

def overlapState (opposed : Bool) : State := (overlapRows opposed,board 4)

theorem overlap_aligned_sat : Satisfiable (overlapState false) := by
  let a (v : Nat) := v != 1 && v != 5
  refine ⟨a,?_,?_⟩
  · simp [overlapState,overlapRows,AffineSystem.Holds,pin,AffineEquation.Holds,a]
    decide +kernel
  · decide +kernel

theorem overlap_opposed_unsat : ¬ Satisfiable (overlapState true) :=
  ParityHub.Controls.overlap_unsat

def triplePins : Rows := [pin 0 false,pin 1 false,pin 2 true,pin 3 true,pin 4 true]

def triangleRows : Rows := triplePins ++ [⟨[5,7],true⟩,⟨[6,8],true⟩,⟨[5,6,9],false⟩]

theorem triangle_unsat : ¬ Satisfiable (triangleRows,board 5) := by
  rintro ⟨a,rows,ordinary⟩
  obtain ⟨pins,signals⟩ := (holds_append ..).mp rows
  have g2 := (pin_exact a 2 true).mp (pins _ (by simp [triplePins]))
  have g3 := (pin_exact a 3 true).mp (pins _ (by simp [triplePins]))
  have g4 := (pin_exact a 4 true).mp (pins _ (by simp [triplePins]))
  have v7 : a 7 = true := (board_exact 5 a).mp ordinary 2 (by decide) g2
  have v8 : a 8 = true := (board_exact 5 a).mp ordinary 3 (by decide) g3
  have v9 : a 9 = true := (board_exact 5 a).mp ordinary 4 (by decide) g4
  have row1 := signals ⟨[5,7],true⟩ List.mem_cons_self
  have row2 := signals ⟨[6,8],true⟩ (by simp)
  have row3 := signals ⟨[5,6,9],false⟩ (by simp)
  change ([a 5,a 7] : List Bool).sum = true at row1
  change ([a 6,a 8] : List Bool).sum = true at row2
  change ([a 5,a 6,a 9] : List Bool).sum = false at row3
  rw [v7] at row1
  rw [v8] at row2
  rw [v9] at row3
  cases x : a 5 <;> cases y : a 6 <;> rw [x] at row1 <;> rw [y] at row2 <;> rw [x,y] at row3 <;>
    first | exact Bool.false_ne_true row1 | exact Bool.false_ne_true row2 | exact Bool.false_ne_true row3.symm

def triangleTickets : List Ticket := [((true,false),false),((false,true),false),((true,true),true)]

theorem triangle_ticket_pairs :
    ∀ x ∈ triangleTickets,∀ y ∈ triangleTickets, ∃ b : Bits,read x.1 b = x.2 ∧ read y.1 b = y.2 := by
  intro x hx y hy
  simp only [triangleTickets,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact ⟨(false,false),rfl,rfl⟩ | exact ⟨(false,true),rfl,rfl⟩ | exact ⟨(true,false),rfl,rfl⟩

theorem triangle_tickets_inconsistent :
    ¬ ∃ b : Bits,∀ x ∈ triangleTickets,read x.1 b = x.2 := by decide +kernel

def unaryBinaryOnly (g : Rows) (rs : Bank) : Bool :=
  rs.all fun x =>
    (!badOne x.1 || incompatible g x.2 []) &&
      rs.all fun y => !badTwo x.1 y.1 || incompatible g x.2 y.2

#eval ([false,true] : List Bool).map fun x =>
  let s := overlapState x
  (x,choosePair 4 (normalized 4 s.1),ParityHub.admitted 4 s.1,admitted 4 s.1,attempt s)

#eval let K := normalized 5 triangleRows
  let bank := rules 5 (5,6) K
  (choosePair 5 K,unaryBinaryOnly triangleRows bank,checked triangleRows bank,attempt (triangleRows,board 5))

theorem rule_count (k : Nat) (p : Pair) (K : Rows) : (rules k p K).length = 2*K.length+4 := by
  simp [rules,List.length_flatMap,Nat.mul_comm,Nat.add_comm]
  omega

#print axioms rule_count
#print axioms overlap_aligned_sat
#print axioms overlap_opposed_unsat
#print axioms triangle_unsat
#print axioms triangle_ticket_pairs
#print axioms triangle_tickets_inconsistent

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair.Controls
