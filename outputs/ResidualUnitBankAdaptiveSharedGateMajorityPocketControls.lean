import ResidualUnitBankAdaptiveSharedGateMajorityPocketPadding

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Controls

open Cslib.Logic.PL
open LinearBarrier

set_option maxHeartbeats 750000
set_option maxRecDepth 4000

def swap (v : Nat) : Nat := if v = 0 then 18 else if v = 18 then 0 else v

theorem swap_injective : Function.Injective swap := by
  have undo (x : Nat) : swap (swap x) = x := by
    by_cases z : x = 0
    · simp [swap,z]
    · by_cases same : x = 18 <;> simp [swap,z,same]
  exact fun _ _ h => Function.LeftInverse.injective undo h

def source : CNF Nat := [[(0,true),(1,true),(2,true)]]

theorem certificate_computes :
    certify (padded swap source) (privateNames source swap 0) = true := by
  decide +kernel

theorem padded_size : (padded swap source).length = 106 := by
  change ((Padding.pad source).relabel swap).length = 106
  rw [CNF.relabel,List.length_map,Padding.pad_row_count]
  decide +kernel

theorem positive_replay : (contract (padded swap source)).Satisfiable ∧
    (contract (padded swap source)).length ≤ 1 :=
  ⟨(contract_padded_sat source swap swap_injective).mpr ⟨fun _ => true,rfl⟩,
    row_bound source swap swap_injective⟩

theorem negative_replay : ¬ (contract (padded swap HornPair.exampleUnsat)).Satisfiable :=
  fun model => HornPair.example_unsat ((contract_padded_sat _ swap swap_injective).mp model)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Controls
