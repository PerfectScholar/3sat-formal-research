import ResidualAffineObservationRankSharedModelTerminal
import ResidualAffineObservationRankSharedStackBridge

/-! Coverage of model-preserving terminal paths suffices for the native 3-SAT entry. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.ModelCoverage

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open Cofactor (Assignment)
open AffineObservationRank.Conditioned.Shared (QueryModel ModelReachable choose)
open AffineObservationRank.Conditioned.Shared.Stack (execute_eq)

set_option maxHeartbeats 1950000
set_option maxRecDepth 14000

/-- Every satisfying assignment of the compiled query survives to an unresolved terminal
    if the raw entry is undecided. -/
theorem solve_none_model_terminal {k cap : Nat} {f : CNF Nat} {a : Assignment}
    (model : QueryModel (query f) a) (stall : solve k cap f = none) :
    ∃ p, ModelReachable k (query f) a p ∧ choose k p = none ∧
      AffineObservationRank.Conditioned.solve k cap p = none := by
  unfold solve at stall
  rw [execute_eq] at stall
  exact AffineObservationRank.Conditioned.Shared.solve_none_model_terminal model stall

theorem positive_none_has_sat_terminal {k cap : Nat} {f : CNF Nat}
    (positive : f ∈ ThreeSAT) (stall : solve k cap f = none) :
    ∃ p, AffineObservationRank.Conditioned.Shared.Reachable k (query f) p ∧
      AffineClauseVolume.Satisfiable p ∧ choose k p = none ∧
        AffineObservationRank.Conditioned.solve k cap p = none := by
  obtain ⟨a,board,clauses⟩ := (query_exact f).mpr positive
  obtain ⟨p,path,terminal,denied⟩ := solve_none_model_terminal ⟨board,clauses⟩ stall
  have ends := AffineObservationRank.Conditioned.Shared.modelReachable_model path
  exact ⟨p,path.reachable,⟨a,ends.1,ends.2⟩,terminal,denied⟩

/-- For each positive input, it suffices to cover the terminals associated with one
    satisfying assignment of its compiled query. -/
theorem P_eq_NP_of_model_terminal_coverage {k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, ∃ a, QueryModel (query f) a ∧
      ∀ p, ModelReachable k (query f) a p → choose k p = none →
        (AffineObservationRank.Conditioned.solve k cap p).isSome = true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_positive_coverage (k := k) (cap := cap) _ enc
  intro f positive
  cases hit : solve k cap f with
  | some b =>
    have trueBit := (solve_exact hit).mpr positive
    rw [trueBit]
  | none =>
    obtain ⟨a,model,closed⟩ := covers f positive
    obtain ⟨p,path,terminal,denied⟩ := solve_none_model_terminal model hit
    have ready := closed p path terminal
    simp [denied] at ready

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.ModelCoverage