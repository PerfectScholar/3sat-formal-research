import ResidualAffineCoverSlackPaddingNative

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 13000
set_option maxHeartbeats 2100000

def spokes (n : Nat) : CNF Nat :=
  (List.range n).map fun v => [(3,true),(v+4,true)]

def positive (n : Nat) : CNF Nat := [[(0,true),(1,false),(2,true)]] ++ spokes n

def negative (n : Nat) : CNF Nat := [[(0,true)],[(0,false)]] ++ spokes n

theorem controls_width (n : Nat) : Narrow (positive n) ∧ Narrow (negative n) := by
  simp [positive,negative,spokes,Narrow]

theorem positive_sat (n : Nat) : (positive n).Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  simp [positive,spokes,CNF.eval_cons,CNF.eval_eq_true_iff,Clause.eval_cons]

theorem negative_unsat (n : Nat) : ¬ (negative n).Satisfiable := by
  rintro ⟨a,ha⟩
  have pos := (CNF.eval_eq_true_iff ..).mp ha [(0,true)] (by simp [negative])
  have neg := (CNF.eval_eq_true_iff ..).mp ha [(0,false)] (by simp [negative])
  cases read : a 0 <;> simp [Clause.eval_cons,read] at pos neg

theorem padded_controls (n : Nat) :
    fixed (padded 5 (positive n)) ∧ fixed (padded 5 (negative n)) ∧
      (padded 5 (positive n)).Satisfiable ∧ ¬ (padded 5 (negative n)).Satisfiable :=
  ⟨padded_fixed (controls_width n).1,padded_fixed (controls_width n).2,
    (padded_sat ..).mpr (positive_sat n),fun h => negative_unsat n ((padded_sat ..).mp h)⟩

#print axioms controls_width
#print axioms positive_sat
#print axioms negative_unsat
#print axioms padded_controls

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding.Controls
