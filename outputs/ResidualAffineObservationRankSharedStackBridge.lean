import ResidualAffineObservationRankSharedTerminal
import PvsNPNativeBridge

/-! The input-dependent stack runs on the positive exact-one image of arbitrary binary 3-SAT. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open ColumnQuotient (Positive Distinct quotient mixed)

open AffineObservationRank.Conditioned.Shared.Stack (execute execute_native execute_exact execute_eq)

set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

def query (f : CNF Nat) : AffineClauseVolume.Query :=
  mixed (quotient (toPositiveOneInExactThreeSATThree f))

theorem query_exact (f : CNF Nat) : AffineClauseVolume.Satisfiable (query f) ↔ f ∈ ThreeSAT := by
  let converted := toPositiveOneInExactThreeSATThree f
  have pos : Positive converted :=
    (OneSAT.positiveCheck_iff _).mp (positive_toPositiveOneInExactThreeSATThree f)
  have distinct : Distinct converted := fun r hr => (exactClauses_toPositiveOneInExactThreeSATThree f r hr).2
  have width : ∀ r ∈ converted, r.length ≤ 3 := fun r hr =>
    (exactClauses_toPositiveOneInExactThreeSATThree f r hr).1.le
  exact (ColumnQuotient.mixed_sat (ColumnQuotient.quotient_positive pos)
    (ColumnQuotient.quotient_width width)).trans
    ((ColumnQuotient.quotient_sat pos distinct).trans
      (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

def solve (k cap : Nat) (f : CNF Nat) : Option Bool := execute k cap (query f)

theorem query_poly : ComputableInPolyTime query encCNF AffineObservationRank.Conditioned.Shared.encQuery :=
  ColumnQuotient.mixed_poly.comp (ColumnQuotient.quotient_poly.comp
    computableInPolyTime_toPositiveOneInExactThreeSATThree)

attribute [local irreducible] execute query in
theorem solve_poly (k cap : Nat) : ComputableInPolyTime (solve k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (execute_native k cap).comp query_poly

theorem solve_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : solve k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (execute_exact hit).trans (query_exact f)

theorem solve_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (first : AffineObservationRank.Conditioned.solve k cap (query f) = some b) :
    solve k cap f = some b := by
  rw [solve,execute_eq]
  exact AffineObservationRank.Conditioned.Shared.solveFuel_retains first

/-- A sufficient coverage theorem only has to cover positive original inputs. -/
theorem P_eq_NP_of_positive_coverage {k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, solve k cap f = some true) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let verdict := fun f => (solve k cap f).getD false
  have time : ComputableInPolyTime verdict encCNF encBool :=
    optionGetDWithInput (solve_poly k cap) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider verdict time _ enc
  intro f
  constructor
  · intro yes
    cases found : solve k cap f with
    | none => simp [verdict,found] at yes
    | some b => exact (solve_exact found).mp (by simpa [verdict,found] using yes)
  · intro positive
    simp [verdict,covers f positive]


theorem solve_none_terminal {k cap : Nat} {f : CNF Nat} (stall : solve k cap f = none) :
    ∃ p, AffineObservationRank.Conditioned.Shared.Reachable k (query f) p ∧
      AffineObservationRank.Conditioned.Shared.choose k p = none ∧
      AffineObservationRank.Conditioned.solve k cap p = none := by
  unfold solve at stall
  rw [execute_eq] at stall
  exact AffineObservationRank.Conditioned.Shared.solve_none_terminal stall

/-- Coverage can be proved specifically for terminal queries reached from positive inputs. -/
theorem P_eq_NP_of_terminal_coverage {k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, ∀ p, AffineObservationRank.Conditioned.Shared.Reachable k (query f) p →
      AffineObservationRank.Conditioned.Shared.choose k p = none →
      (AffineObservationRank.Conditioned.solve k cap p).isSome = true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_positive_coverage (k := k) (cap := cap) _ enc
  intro f positive
  cases found : solve k cap f with
  | none =>
    obtain ⟨p,path,terminal,declined⟩ := solve_none_terminal found
    have reply := covers f positive p path terminal
    simp [declined] at reply
  | some b =>
    have yes := (solve_exact found).mpr positive
    simp [yes]
end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack