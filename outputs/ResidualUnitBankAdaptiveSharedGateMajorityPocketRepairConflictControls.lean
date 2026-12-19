import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairConflict
import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.Controls

open Cslib.Logic.PL Cslib.Complexity
open MajorityPocket (pocket)
open Repair.Controls (blocked blockedArea blockedPlan)

set_option maxHeartbeats 500000
set_option maxRecDepth 2500

theorem one_conflict_identified : conflict blockedPlan = [(2,true)] := by decide +kernel

theorem one_conflict_resolved : check blocked blockedArea = true := by decide +kernel

def chain : CNF Nat :=
  [[(0,true),(1,true),(5,true)],[(0,false),(2,true),(5,true)],[(1,false),(2,true),(5,false)],
   [(2,false),(3,true),(5,true)],[(2,false),(3,true),(0,false)],[(2,false),(4,true),(5,true)],
   [(4,false),(3,true),(0,false)]]

abbrev chainArea := pocket ((chain,5),0)
abbrev start := prepare chain chainArea

theorem first_names : conflict start = [(2,true)] := by decide +kernel

theorem second_names : conflict (advance start) = [(4,true)] := by decide +kernel

theorem one_round_insufficient : feasible (advance start) = false := by decide +kernel

theorem two_rounds_succeed : feasible (advance (advance start)) = true := by decide +kernel

theorem closes_chain : check chain chainArea = true := by decide +kernel

theorem contracts_chain : contract chain = [] := by
  have listed : chainArea ∈ areas chain := pocket_listed (root := 5) (seed := 0)
    (by decide +kernel) (by decide +kernel) closes_chain
  have all : ∀ c ∈ chain,TwoTerminal.touches chainArea c = true := by decide +kernel
  change chain.filter (fun c => !TwoTerminal.touches (areas chain).flatten c) = []
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  obtain ⟨l,hl,inside⟩ := (TwoTerminal.touches_iff ..).mp (all c hc)
  have removed : l.1 ∈ (areas chain).flatten := List.mem_flatten.mpr ⟨chainArea,listed,inside⟩
  have yes := (TwoTerminal.touches_iff (areas chain).flatten c).mpr ⟨l,hl,removed⟩
  simp [yes]

def impossible : Plan := ([[(0,true)],[(0,false)]],[],[0])

theorem closed_conflict : conflict impossible = [] ∧ ¬ impossible.1.Satisfiable := by
  have empty : conflict impossible = [] := by decide +kernel
  exact ⟨empty,empty_conflict_unsat (by decide +kernel) (by decide +kernel) empty⟩

def choice : Plan :=
  ([[(0,true),(1,true)],[(0,false),(2,true)],[(1,false),(3,true)],[(1,false),(2,true),(3,true)]],
   [],[0,1])

theorem choice_requires_some_flip : conflict choice = [(2,true),(3,true)] := by decide +kernel

theorem both_make_ternary : BinaryCells.binary (trim (advance choice)) = false ∧ feasible (close choice) = false := by
  decide +kernel

theorem just_first_is_binary_and_sat : feasible (choice.1,choice.2.1,2 :: choice.2.2) = true := by
  decide +kernel

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.Controls
