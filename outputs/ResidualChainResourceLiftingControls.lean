import ResidualChainResourceLiftingWitness
import ResidualChainResourceMatchingControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

def merged_with_cycle : CNF Nat :=
  [[(0,true)],[(1,true)],[(5,true)],[(4,false)],
   sourceClause (0,10,2),sourceClause (1,11,2),sourceClause (2,12,4),
   sourceClause (5,13,6),sourceClause (6,14,5),[(10,false),(11,false)]]

theorem shared_and_cyclic_demands :
    roots merged_with_cycle = [0,1,5] ∧ demands merged_with_cycle = [[12,10],[12,11]] := by
  decide +kernel

theorem shared_and_cyclic_lift :
    checked merged_with_cycle = true ∧ inspect merged_with_cycle = some true ∧ merged_with_cycle.Satisfiable := by
  have ok : checked merged_with_cycle = true := by decide +kernel
  have yes : inspect merged_with_cycle = some true := by decide +kernel
  exact ⟨ok,yes,(inspect_exact yes).mp rfl⟩

theorem shared_and_cyclic_witness :
    merged_with_cycle.eval (TernaryTable.assignment (replay (merged_with_cycle,[12]))) = true := by
  decide +kernel

def split : CNF Nat :=
  [[(0,true)],[(3,false)],sourceClause (0,10,3),sourceClause (0,11,3),[(10,false),(11,false)]]

theorem split_projection :
    (split.all coversClause && separated split) = true ∧
      functional (network split).1 = false ∧ attempt split (demands split) = some true ∧ inspect split = none := by
  decide +kernel

theorem split_unsat : ¬ split.Satisfiable := by
  rintro ⟨a,model⟩
  have all := (CNF.eval_eq_true_iff ..).mp model
  have start : a 0 = true := by
    simpa [Clause.eval_cons,Literal.eval] using all [(0,true)] (by simp [split])
  have stop : a 3 = false := by
    simpa [Clause.eval_cons,Literal.eval] using all [(3,false)] (by simp [split])
  have first : a 10 = true := by
    simpa [sourceClause,Clause.eval_cons,Literal.eval,start,stop] using
      all (sourceClause (0,10,3)) (by simp [split])
  have second : a 11 = true := by
    simpa [sourceClause,Clause.eval_cons,Literal.eval,start,stop] using
      all (sourceClause (0,11,3)) (by simp [split])
  have clash := all [(10,false),(11,false)] (by simp [split])
  simp [Clause.eval_cons,Literal.eval,first,second] at clash

theorem independent_conflict_declined :
    inspect ChainMatching.Resources.Controls.withResidual = none := by decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.Controls
