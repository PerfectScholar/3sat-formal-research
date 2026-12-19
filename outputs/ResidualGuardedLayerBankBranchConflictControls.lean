import ResidualGuardedLayerBankBranchConflictNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 4500000

def fixture (flipped : Bool) : Query :=
  ([[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]],
    [[[(0,false),(1,false)]],[[(3,false),(4,flipped)]]])

def cap (flipped : Bool) : Nat := if flipped then 1 else 2

theorem same_supports : (source (fixture true)).map (List.map Prod.fst) =
    (source (fixture false)).map (List.map Prod.fst) := rfl

theorem mixed_empty (flipped : Bool) : mixed (normalize (fixture flipped)) = [] := by
  cases flipped <;> decide +kernel

theorem prior_declines (flipped : Bool) : Branch.solve (cap flipped) (fixture flipped) = none := by
  cases flipped <;> decide +kernel

theorem packed_control (flipped : Bool) : packed 2 (board (normalize (fixture flipped))) = !flipped := by
  cases flipped <;> decide +kernel

theorem below_cap_declines (flipped : Bool) : Board.solve (cap flipped - 1) (fixture flipped) = none := by
  cases flipped <;> decide +kernel

theorem capped_accepts (flipped : Bool) :
    checked (cap flipped) (source (fixture flipped),fixture flipped) = some true := by
  cases flipped <;> decide +kernel

theorem both_sat (flipped : Bool) : (source (fixture flipped)).Satisfiable := (checked_exact (capped_accepts flipped)).mp rfl

theorem cap_is_least (flipped : Bool) : IsLeast
    {n : Nat | ∃ xs : Names, xs.length = n ∧ ∃ m,Compatible (erase (normalize (fixture flipped)) xs) m} (cap flipped) := by
  let q := fixture flipped
  have got : Board.solve (cap flipped) q = some true := by
    simpa only [checked,beq_self_eq_true,ite_true,q] using capped_accepts flipped
  obtain ⟨xs,atMost,shape⟩ := (solve_iff (cap flipped) q).mp ⟨true,got⟩
  have atLeast {ys : Names} (possible : ∃ m, Compatible (erase (normalize q) ys) m) : cap flipped ≤ ys.length := by
    by_contra! small
    have fits : ys.length ≤ cap flipped - 1 := by omega
    obtain ⟨b,solved⟩ := (solve_iff (cap flipped - 1) q).mpr ⟨ys,fits,possible⟩
    rw [show Board.solve (cap flipped - 1) q = none from below_cap_declines flipped] at solved
    contradiction
  refine ⟨⟨xs,Nat.le_antisymm atMost (atLeast shape),shape⟩,?_⟩
  rintro n ⟨ys,eq,possible⟩
  exact eq ▸ atLeast possible

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Controls
