import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceModFourFeedback
import ResidualNAEQuadraticSignedBalanceAffineFeedbackDirect

namespace CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceModFourFeedbackDirect

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General
open CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Rs := encList encCoupling
private abbrev E := encEnergy
private abbrev O := encOption B

def decideDirect (k : Nat) (e : Energy) : Option Bool :=
  SignedBalanceModFourFeedback.solve k (SignedCliqueDirect.encode e.2) (SignedCliqueDirect.target e)

theorem direct_exact (k : Nat) {e : Energy} {b : Bool} (h : decideDirect k e=some b) :
    b=true↔Feasible e :=
  (SignedBalanceModFourFeedback.solve_exact k _ _ _ h).trans (SignedCliqueDirect.encode_exact e)

theorem direct_poly (k : Nat) : ComputableInPolyTime (decideDirect k) E O :=
  (SignedBalanceModFourFeedback.solve_poly k).comp
    ((SignedCliqueDirect.encode_poly.comp (snd I Rs)).prod
      (intBin_sub' (fst I Rs) (Budget.floor_poly.comp (snd I Rs))))

def combinedOracle (k : Nat) (e : Energy) : Option Bool :=
  (decideDirect k e).orElse fun _=>SignedBalanceAffineFeedbackDirect.combinedOracle k e

theorem combined_sound (k : Nat) : AggregateOracleSound (combinedOracle k) := by
  intro e b hit
  cases h : decideDirect k e with
  | none => exact SignedBalanceAffineFeedbackDirect.combined_sound k (show SignedBalanceAffineFeedbackDirect.combinedOracle k e=some b from by
      simpa [combinedOracle,h] using hit)
  | some c => exact direct_exact k (show decideDirect k e=some b from by
      simpa [combinedOracle,h] using hit)

theorem combined_poly (k : Nat) : ComputableInPolyTime (combinedOracle k) E O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly (direct_poly k) (SignedBalanceAffineFeedbackDirect.combined_poly k)

def unified (k : Nat) (e : Energy) : Option Bool :=
  (decideDirect k e).orElse fun _=>
    (aggregateOracleDecide (combinedOracle k) e).orElse fun _=>SignedBalanceAffineFeedbackDirect.unified k e

theorem unified_exact (k : Nat) {e : Energy} {b : Bool} (hit : unified k e=some b) :
    b=true↔Feasible e := by
  cases h : decideDirect k e with
  | some c => exact direct_exact k (show decideDirect k e=some b from by simpa [unified,h] using hit)
  | none =>
    cases h2 : aggregateOracleDecide (combinedOracle k) e with
    | none => exact SignedBalanceAffineFeedbackDirect.unified_exact k (show SignedBalanceAffineFeedbackDirect.unified k e=some b from by
        simpa [unified,h,h2] using hit)
    | some c =>
      have answer : aggregateOracleDecide (combinedOracle k) e=some b := by simpa [unified,h,h2] using hit
      exact aggregate_oracle_decide_exact (oracle:=combinedOracle k) (combined_sound k) answer

theorem unified_poly (k : Nat) : ComputableInPolyTime (unified k) E O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly (direct_poly k)
    (CliqueBalance.Recover.FourBoundary.or_else_poly (aggregate_oracle_decide_poly (combined_poly k))
      (SignedBalanceAffineFeedbackDirect.unified_poly k))

theorem unified_preserves (k : Nat) {e : Energy} {b : Bool} (old : SignedBalanceAffineFeedbackDirect.unified k e=some b) :
    unified k e=some b := by
  cases h : decideDirect k e with
  | some c =>
    have eq : c=b := Bool.eq_iff_iff.mpr ((direct_exact k h).trans (SignedBalanceAffineFeedbackDirect.unified_exact k old).symm)
    simp [unified,h,eq]
  | none =>
    cases h2 : aggregateOracleDecide (combinedOracle k) e with
    | none => simp [unified,h,h2,old]
    | some c =>
      have eq : c=b := Bool.eq_iff_iff.mpr ((aggregate_oracle_decide_exact (combined_sound k) h2).trans
        (SignedBalanceAffineFeedbackDirect.unified_exact k old).symm)
      simp [unified,h,h2,eq]

theorem P_eq_NP_of_unified_complete (k : Nat)
    (total : ∀ e,Fixed.run e=none→∃ b,unified k e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(unified k e).getD false
  have native : ComputableInPolyTime check E B := optionGetDWithInput (unified_poly k) (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using unified_exact k hit

#print axioms direct_exact
#print axioms direct_poly
#print axioms unified_exact
#print axioms unified_poly
#print axioms unified_preserves
#print axioms P_eq_NP_of_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceModFourFeedbackDirect


