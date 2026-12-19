import ResidualGuardedLayerCutLower
import ResidualGuardedLayerCutDecode

namespace CanonicalResidual.GuardedLayerCut.Controls

open Cslib.Logic.PL

def context (openFirst : Bool) : CNF Nat := [[(0,openFirst)],[(1,true)],[(2,false)],[(3,true)]]

def fixture (openFirst : Bool) : CNF Nat := source (pairs 2) (context openFirst)

theorem same_supports : (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) := rfl

theorem raw_replay (openFirst : Bool) : solveRaw (fixture openFirst) = some openFirst := by
  cases openFirst <;> decide +kernel

theorem paired_models (openFirst : Bool) : (fixture openFirst).Satisfiable ↔ openFirst = true :=
  (solveRaw_exact (raw_replay openFirst)).symm

def changedHeader : CNF Nat := [(wire 0,false)] :: (fixture false).tail

theorem changed_header_declines : solveRaw changedHeader = none := by decide +kernel

theorem changed_header_has_model : changedHeader.Satisfiable :=
  ⟨fun v => v == exterior 1 || v == exterior 3,by decide +kernel⟩

theorem twelve_layers_size : (frame (pairs 12)).length = 26 ∧
    ∀ g : CNF Nat, (∀ a, g.eval a = true ↔ Cut (pairs 12) a) → 4096 ≤ g.length := by
  exact ⟨paired_frame_size 12,cnf_lower 12⟩

end CanonicalResidual.GuardedLayerCut.Controls
