import ResidualScopeGuardWitnessPropagationNative
import ResidualScopeGuardWitnessObligationsExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Examples

open Cslib.Logic.PL
open GuardImplicationTable (collect graph)

theorem prior_decline_now_exact :
    let f := Obligations.Examples.transitive false
    let hs := pool f
    Obligations.project (f,hs) = none ∧ run ((f,hs),[2]) = some false ∧ run ((f,hs),[2,3]) = some true := by
  decide +kernel

def guardedPair (bit : Bool) : CNF Nat :=
  [[(0,true),(1,true)],[(0,false),(2,true)],[(2,false),(3,true)],[(0,false),(1,false),(3,bit)]]

theorem dropped_only_with_kept_path :
    ((compile (guardedPair true,[0,1])).map List.length) = some 3 ∧
    run ((guardedPair true,[0,1]),[2,3]) = some true ∧ compile (guardedPair false,[0,1]) = none := by
  decide +kernel

def circular : CNF Nat := [[(0,true)],[(1,true)],[(0,false),(1,false)]]

theorem self_support_rejected :
    guarded (collect (graph (Obligations.frame circular))) [(0,false),(1,false)] = true ∧
    (base (circular,[0,1])).eval (fun _ => true) = true ∧ compile (circular,[0,1]) = none ∧
    ¬ circular.Satisfiable := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,model⟩
  have first := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by simp [circular])
  have second := (CNF.eval_eq_true_iff ..).mp model [(1,true)] (by simp [circular])
  have on : a 0 = true := by simpa [Clause.eval_cons,Clause.eval_nil] using first
  have next : a 1 = true := by simpa [Clause.eval_cons,Clause.eval_nil] using second
  have impossible := (CNF.eval_eq_true_iff ..).mp model [(0,false),(1,false)] (by simp [circular])
  simp [Clause.eval_cons,Clause.eval_nil,on,next] at impossible

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Examples
