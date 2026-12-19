import ResidualProbeSharedSeedPairDoubleCoverSearchWork

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL

private def cliqueFour : Edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem budget_four_clique_controls :
    solve (cliqueFour,2) = false ∧ solve (cliqueFour,3) = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro answer
    obtain ⟨t,cover,budget⟩ := (solve_exact (cliqueFour,2)).mp answer
    have fixed := (checked_one_iff_fixed cliqueFour).mp (by decide +kernel)
    have nonempty : cliqueFour ≠ [] := by decide +kernel
    have lower := Tie.stalled_strict_bound fixed nonempty cover
    have count : (vertices cliqueFour).toFinset.card = 4 := by decide +kernel
    omega
  · apply (solve_exact (cliqueFour,3)).mpr
    refine ⟨{0,1,2},?_,by decide +kernel⟩
    unfold edgeCover cliqueFour
    decide +kernel

theorem empty_tree_control : runSearch 1 (([],0) : SearchQuery) = (true,1) := by
  decide +kernel

theorem binary_cnf_controls :
    solveSAT [[(2^17,true),(2^21,false),(2^31,true)]] = true ∧
      solveSAT [[(2^17,true)],[(2^17,false)]] = false ∧
      solveSAT ([[]] : CNF Nat) = false := by
  constructor
  · apply (solve_sat_exact _).mpr
    exact ⟨fun _ => true,by simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]⟩
  constructor
  · apply Bool.eq_false_iff.mpr
    intro answer
    obtain ⟨_,holds⟩ := (solve_sat_exact _).mp answer
    simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at holds
  · apply Bool.eq_false_iff.mpr
    intro answer
    obtain ⟨_,holds⟩ := (solve_sat_exact _).mp answer
    simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_nil] at holds

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
