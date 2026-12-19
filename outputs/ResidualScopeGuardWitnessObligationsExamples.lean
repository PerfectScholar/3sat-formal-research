import ResidualScopeGuardWitnessObligations

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations.Examples

open Cslib.Logic.PL

def fork (b : Bool) : CNF Nat := [[(0,true)],[(0,false),(1,true)],[(0,false),(2,b)]]

theorem fork_comparison (b : Bool) :
    Chains.contract (fork b) = fork b ∧ ((project (fork b,pool (fork b))).map List.length) = some 2 := by
  cases b <;> decide +kernel

def transitive (b : Bool) : CNF Nat :=
  [[(0,true)],[(1,true)],[(0,false),(1,true)],[(1,false),(2,true)],[(0,false),(2,b),(3,true)]]

theorem transitive_accepted :
    0 ∈ (Chains.contract (transitive true)).vars ∧
    project (transitive true,pool (transitive true)) = some [[(2,true)],[(2,true)]] := by
  decide +kernel

theorem transitive_flipped_declines : project (transitive false,pool (transitive false)) = none := by
  decide +kernel

def testAssignment (v : Nat) : Bool := v == 2

theorem dropping_without_guard_unsound :
    (emit (context (transitive false,pool (transitive false)),transitive false)).eval testAssignment = true ∧
      ¬ ∃ b : Nat → Bool, (∀ v, v ∉ pool (transitive false) → b v = testAssignment v) ∧
        (transitive false).eval b = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨b,agree,model⟩
  have on : b 0 = true := by
    have check := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by simp [transitive])
    simpa [Clause.eval_cons,Clause.eval_nil] using check
  have two : b 2 = true := agree 2 (by decide +kernel)
  have three : b 3 = false := agree 3 (by decide +kernel)
  have check := (CNF.eval_eq_true_iff ..).mp model [(0,false),(2,false),(3,true)] (by simp [transitive])
  simp [Clause.eval_cons,Clause.eval_nil,on,two,three] at check

theorem blocked_source_refutes : project ([[(0,true)],[(0,false)]],[0]) = some [[]] := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations.Examples
