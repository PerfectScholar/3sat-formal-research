import ResidualUnitBankAdaptiveSharedGateMajorityPocketTernaryShortening

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 550000
set_option maxRecDepth 2500

def chain : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,true),(2,true)],[(2,false),(1,true),(3,true)]]

theorem first_round_leaves_last : step chain =
    [[(0,false),(1,true)],[(1,true),(2,true)],[(2,false),(1,true),(3,true)]] := by decide +kernel

theorem second_round_is_binary : close chain =
    [[(0,false),(1,true)],[(1,true),(2,true)],[(1,true),(3,true)]] := by decide +kernel

theorem chain_decided : run chain = some true := by decide +kernel

def sharedPair : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)]]

theorem separate_row_tests_stall : close sharedPair = sharedPair := by decide +kernel

theorem combined_rows_are_binary (a : Nat → Bool) :
    sharedPair.eval a = Clause.eval a [(0,true),(1,true)] := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [sharedPair,CNF.eval_cons,Clause.eval_cons,Literal.eval,h₀,h₁,h₂]

def optionalThird : Query :=
  (([[(0,true)],[(1,true)],[(0,true),(1,true),(2,true)]],[],[]),[0,1,2])

def forcedThird : Query :=
  (([[(0,true)],[(1,true)],[(2,true)],[(0,true),(1,true),(2,true)]],[],[]),[0,1,2])

theorem old_pick_sees_ternary_guard : guards optionalThird = [[(0,false),(1,false),(2,false)]] ∧
    WidthGuard.pick optionalThird = none := by decide +kernel

theorem guarded_pick_releases_two :
    pickGuarded optionalThird = some (optionalThird.1.1,[],[0,1]) := by decide +kernel

theorem forced_frame_satisfiable : (frame forcedThird).Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

theorem no_binary_releases_when_all_forced : ¬ ∃ a : Nat → Bool,feasible (realize forcedThird.1 forcedThird.2 a) = true := by
  have frameWide : ∀ c ∈ frame forcedThird,c.length ≤ 3 := by decide +kernel
  have binary : Binary (guarded forcedThird) := by decide +kernel
  have answer : TwoSAT.solve (guarded forcedThird) = false := by decide +kernel
  intro witness
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨binary,(guarded_sat_iff forcedThird frameWide).mpr witness⟩
  exact Bool.false_ne_true (answer.symm.trans yes)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening.Controls
