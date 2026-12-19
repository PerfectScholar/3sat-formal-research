import ResidualTwoWideBinaryClosure
import ResidualTwoClauseBinaryLinear
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.TwoWideBinaryClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

theorem initial_step (f : CNF Nat) :
    step (prepare f) [] = TwoClauseConsequences.learned f := by
  simp [step,prepare,frame,TwoClauseConsequences.learned]

theorem linear_close_empty {f : CNF Nat} (shape : HornPair.LinearThree f) : close (prepare f) = [] := by
  have stop : step (prepare f) [] = [] :=
    (initial_step f).trans (TwoClauseConsequences.linear_learned_empty shape)
  rw [close_eq,atRound,Function.iterate_fixed stop]

theorem linear_closedFormula {f : CNF Nat} (shape : HornPair.LinearThree f) : closedFormula f = f := by
  simp [closedFormula,linear_close_empty shape]

theorem P_eq_NP_if_fixed_backend_total (decider : CNF Nat → Bool)
    (poly : ComputableInPolyTime decider encCNF encBool)
    (complete : ∀ f : CNF Nat, (∀ r ∈ f,r.length ≤ 3) → f ≠ [] →
      close (prepare f) = [] → (decider f = true ↔ f.Satisfiable))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.P_eq_NP_if_linear_decided
    decider poly _ enc
  intro f shape nonempty
  exact complete f (fun r hr => (shape.1 r hr).1.le) nonempty (linear_close_empty shape)

end CanonicalResidual.TwoWideBinaryClosure
