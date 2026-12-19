import ResidualCNFPinHallCofactorFactored
import ResidualCNFPinHallCofactorAntichainCore

namespace CanonicalResidual.CNFPinHall.CofactorKeys.FactoredControls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Antichain (pin scope source hallProblem trim_full query every_query_extends)

set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

theorem empty_projection_exact (n : Nat) (x : Nat → Bool) :
    CNF.eval x ([] : CNF Nat) = true ↔
      ∃ a, (trim (hallProblem n)).eval (blend (scope n) x a) = true := by
  rw [trim_full]
  constructor
  · intro _
    obtain ⟨a,model,agrees⟩ := every_query_extends (fun i : Fin n => x (pin i.val))
    have same : blend (scope n) x a = a := by
      funext v
      by_cases inside : (scope n).contains v = true
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp inside)
        have used : (pin i.val,x (pin i.val)) ∈ query (fun j : Fin n => x (pin j.val)) :=
          (Antichain.query_pin _ i _).mpr rfl
        simpa only [blend,ite_eq_left inside] using (agrees _ used).symm
      · simp only [blend,ite_eq_right inside]
    exact ⟨a,by rw [same]; exact model⟩
  · intro _
    rfl

def requests : List (Clause Nat) :=
  [query (fun _ : Fin 2 => false), query (fun i : Fin 2 => i.val == 0),
    query (fun i : Fin 2 => i.val == 1), query (fun _ : Fin 2 => true), [(99,true)]]

def allCases : CriticalBatch := (((source 2,scope 2),[]),requests)

theorem two_blocks_compiled_once :
    (GuardFactor.compile (source 2,scope 2)).isSome = true ∧
      ((GuardFactor.compile (source 2,scope 2)).getD []).length = 2 := by
  decide +kernel

theorem batch_replay :
    batchFactored allCases = [some true,some true,some true,some true,none] := by
  unfold batchFactored
  rw [prepareCritical_exact]
  change dispatchFactored ((scope 2,trim (hallProblem 2)),requests) = _
  rw [trim_full]
  decide +kernel

theorem whole_replay : runFactored (hallProblem 2) = some true := by
  unfold runFactored
  rw [trim_full]
  decide +kernel

def needs (x y : Nat) (b : Bool) : CNF Nat :=
  [[(0,b),(x,false),(y,false)],[(0,b),(x,false),(y,true)],
   [(0,b),(x,true),(y,false)],[(0,b),(x,true),(y,true)]]

def coupled (opposed : Bool) : Problem := (needs 1 2 true ++ needs 3 4 (!opposed),[0])

theorem shared_pin_agreement_is_required :
    runFactored (coupled false) = some true ∧ runFactored (coupled true) = some false := by
  decide +kernel

#print axioms empty_projection_exact
#print axioms two_blocks_compiled_once
#print axioms batch_replay
#print axioms whole_replay
#print axioms shared_pin_agreement_is_required

end CanonicalResidual.CNFPinHall.CofactorKeys.FactoredControls
