import ResidualGuardedLayerBankBranchNative
import ResidualGuardedLayerBankBranchCost

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Controls

open Cslib.Logic.PL

def fixture (allows : Bool) : Query :=
  ([[(1,allows)],[(0,true),(1,true),(2,false)]],[[[(0,true)]],[[(0,false)],[(1,true)]]])

theorem one_mixed (allows : Bool) : mixed (normalize (fixture allows)) = [0] := by
  cases allows <;> decide +kernel

theorem older_declines (allows : Bool) : Horn.solve (fixture allows) = none := by
  cases allows <;> decide +kernel

theorem zero_declines (allows : Bool) : solve 0 (fixture allows) = none := by
  cases allows <;> decide +kernel

theorem raw_pair (allows : Bool) : checked 1 (source (fixture allows),fixture allows) = some allows := by
  cases allows <;> decide +kernel

theorem paired_sat (allows : Bool) : (source (fixture allows)).Satisfiable ↔ allows = true :=
  (checked_exact (raw_pair allows)).symm

theorem same_supports : (source (fixture true)).map (List.map Prod.fst) = (source (fixture false)).map (List.map Prod.fst) := rfl

theorem first_closed (allows : Bool) : impossible (cut (normalize (fixture allows)) (0,false)) = true := by
  cases allows <;> decide +kernel

theorem prefix_skips (allows : Bool) (k : Nat) (tail mask : Names) :
    search k (cut (normalize (fixture allows)) (0,false)) tail mask = false := search_dead (first_closed allows)

theorem prefix_one_node (allows : Bool) (k : Nat) (tail mask : Names) :
    charged (fun _ => 1) k (cut (normalize (fixture allows)) (0,false)) tail mask = 1 :=
  charged_dead _ _ _ _ _ (first_closed allows)

theorem minimum_one (allows : Bool) : IsLeast
    {n : Nat | ∃ xs : Names, xs.length = n ∧ ∃ m, Compatible (erase (normalize (fixture allows)) xs) m} 1 := by
  refine ⟨⟨[0],rfl,fun x => x == 1,?_⟩,?_⟩
  · apply (board_exact ..).mp
    cases allows <;> decide +kernel
  · rintro n ⟨xs,eq,m,shape⟩
    rw [← eq,← show (mixed (normalize (fixture allows))).length = 1 by simp [one_mixed allows]]
    exact mixed_minimum shape

def exteriorConflict : Query := ([[(0,true),(1,true),(2,true)]],[[[(0,false),(1,false)]]])

theorem exterior_no_mixed : mixed (normalize exteriorConflict) = [] := by decide +kernel

theorem exterior_auto_declines : solve 1 exteriorConflict = none := by decide +kernel

theorem exterior_supplied_accepts : accept 1 (normalize exteriorConflict,[0]) = some true := by decide +kernel

theorem exterior_sat : (source exteriorConflict).Satisfiable := by
  apply (source_sat _).mpr
  obtain ⟨a,yes⟩ := (accept_exact exterior_supplied_accepts).mp rfl
  exact ⟨a,(normalize_exact ..).mp yes⟩

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Controls
