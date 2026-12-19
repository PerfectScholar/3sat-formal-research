import ResidualCoveredPhaseInterfaceNative
import ResidualCheckedBinaryInterfaceControls

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface.Controls

open Cslib.Logic.PL Cslib.Complexity
open BoundedPivot (phase outsideRows)
open BinaryComponentInterface (majority binary_cnf_majority)
open TwoNameComponentQuotient (Names)

set_option maxHeartbeats 7600000
set_option maxRecDepth 23000

def chain : CNF Nat := CheckedBinaryInterface.Controls.equalThree

def alternate : CNF Nat :=
  [[(0,true),(2,false)],[(0,false),(2,true)],[(2,true),(1,false)],[(2,false),(1,true)]]

def guarded (b : Bool) (f : CNF Nat) : CNF Nat := f.map fun r => r ++ [(20,b)]

def repeated : CNF Nat := guarded true chain ++ guarded false chain
def different : CNF Nat := guarded true chain ++ guarded false alternate

theorem same_phase_fast :
    (phase (repeated,20) false).length * (phase (repeated,20) true).length = 16 ∧
    fast (repeated,20) = some chain ∧ chain.length = 4 := by decide +kernel

theorem repeated_at_zero : (prepare 0 (repeated,pinnedExcept repeated 20)).isSome = true := by
  decide +kernel

theorem different_no_fast : fast (different,20) = none := by decide +kernel

private theorem different_phases :
    phase (different,20) false = chain ∧ phase (different,20) true = alternate ∧
    outsideRows (different,20) = [] := by decide +kernel

private theorem chains_same (a : Nat → Bool) : chain.eval a = alternate.eval a := by
  cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
    simp [chain,CheckedBinaryInterface.Controls.equalThree,alternate,CNF.eval,Clause.eval,Literal.eval,a0,a1,a2]

theorem different_semantic : ∃ g, semantic (different,20) = some g ∧ ∀ r ∈ g,r.length ≤ 2 := by
  have thin : ∀ r ∈ chain,r.length ≤ 2 := by simp [chain,CheckedBinaryInterface.Controls.equalThree]
  have wide : ∀ r ∈ different,r.length ≤ 3 := by
    simp [different,guarded,chain,CheckedBinaryInterface.Controls.equalThree,alternate]
  have exact_ (a : Nat → Bool) : chain.eval a = true ↔
      (ContextualBinaryPivot.frame (different,20)).eval a = true ∧
      ∃ b : Bool,(phase (different,20) b).eval a = true := by
    rw [Bool.exists_bool,different_phases.1,different_phases.2.1,← chains_same a]
    simp [ContextualBinaryPivot.frame,different_phases.2.2]
  have ok := (ContextualBinaryPivot.summary_complete wide).mpr ⟨chain,thin,exact_⟩
  cases h : ContextualBinaryPivot.summary (different,20) with
  | none => simp [h] at ok
  | some g =>
    refine ⟨g,?_,ContextualBinaryPivot.summary_shape h⟩
    simp [semantic,BinaryCoverProfile.summary_eq,h,ContextualBinaryPivot.output,
      ContextualBinaryPivot.remaining,different_phases.2.2]

theorem different_at_zero :
    ∃ g, prepare 0 (different,pinnedExcept different 20) = some g := by
  obtain ⟨g,h,thin⟩ := different_semantic
  have yes : probe (different,20) = some g := by simp [probe,different_no_fast,h]
  have closeEq := close_single_private (s := pinnedExcept different 20)
    (by decide +kernel) (by decide +kernel)
    (by simp [pinnedExcept])
    (fun v hv hne => by simp [pinnedExcept,CNF.mem_distinctVars,hv,hne]) yes
  have size : narrow g.dedup = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))
  exact ⟨g.dedup,by simp [prepare,finish,closeEq,size]⟩

theorem different_old_cut_declines :
    PrivatePivotBinaryInterface.prepare 0 (different,pinnedExcept different 20) = none := by
  decide +kernel

theorem different_old_entry_declines : PrivatePivotBinaryInterface.solveWith 0 different = none := by
  decide +kernel

theorem different_solved : solveWith 0 different = some true := by
  obtain ⟨g,h⟩ := different_at_zero
  have chosen := solve_with_admits (pins_except_mem (f := different) (v := 20) (by decide +kernel)) h
  have model : different.Satisfiable := ⟨fun _ => false,by decide +kernel⟩
  rw [(prepare_exact h).mpr model] at chosen
  exact chosen

def parity : CNF Nat := CheckedBinaryInterface.Controls.evenThree
def x01 : Nat → Bool := ([0,1] : Names).contains
def x02 : Nat → Bool := ([0,2] : Names).contains
def x12 : Nat → Bool := ([1,2] : Names).contains
def x012 : Nat → Bool := ([0,1,2] : Names).contains

private theorem majority_three : majority x01 x02 x12 = x012 := by
  funext v
  by_cases zero : v = 0
  · simp [zero,majority,BinaryComponentInterface.vote,x01,x02,x12,x012]
  by_cases one : v = 1
  · simp [one,majority,BinaryComponentInterface.vote,x01,x02,x12,x012]
  by_cases two : v = 2
  · simp [two,majority,BinaryComponentInterface.vote,x01,x02,x12,x012]
  simp [zero,one,two,majority,BinaryComponentInterface.vote,x01,x02,x12,x012]

theorem parity_no_binary {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) :
    ¬ Projection (parity,20) g := by
  intro proposal
  have a := (proposal.1 x01).mpr ⟨false,by decide +kernel⟩
  have b := (proposal.1 x02).mpr ⟨true,by decide +kernel⟩
  have c := (proposal.1 x12).mpr ⟨true,by decide +kernel⟩
  obtain ⟨bit,passed⟩ := (proposal.1 _).mp (binary_cnf_majority thin a b c)
  rw [majority_three] at passed
  have no : ∀ b : Bool, parity.eval (Function.update x012 20 b) = false := by decide +kernel
  rw [no] at passed
  contradiction

theorem parity_declines : probe (parity,20) = none := by
  have front : outsideRows (parity,20) = [] := by decide +kernel
  have start : fast (parity,20) = none := by decide +kernel
  cases hs : semantic (parity,20) with
  | none => simp [probe,start,hs]
  | some f =>
    obtain ⟨g,hg,eq⟩ := Option.map_eq_some_iff.mp hs
    rw [BinaryCoverProfile.summary_eq] at hg
    have same : g = f := by
      simpa [ContextualBinaryPivot.output,ContextualBinaryPivot.remaining,front] using eq
    subst f
    exact (parity_no_binary (ContextualBinaryPivot.summary_shape hg) (semantic_exact hs)).elim

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface.Controls
