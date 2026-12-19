import ResidualAffinePhaseMaskGramAlternationGuardedPairEnvelopeNative
import ResidualAffinePhaseMaskGramAlternationGuardedMatchingBarrier
import ResidualNAEClosureFixtures

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open Envelope.MatchingBarrier (PhaseShape Matching Wide)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def fanoQuery : Query := ([],CanonicalResidual.NAE.fano)

theorem fano_matching_slices :
    ∀ v ∈ fanoQuery.2.distinctVars, ∀ b : Bool, PhaseShape v (fanoQuery.2.restrict v b) := by
  unfold PhaseShape Matching Wide
  decide +kernel

theorem fano_fixed_at_one : Envelope.sweep fanoQuery = fanoQuery :=
  Envelope.MatchingBarrier.all_single_guards_fixed _ fano_matching_slices

theorem fano_one_same_normalization : same (single fanoQuery 1) ([] : Equations) = true := by
  decide +kernel

theorem fano_pair_before_retrim_live : ∀ a b : Bool,
    XORSAT.solve (prepare (slice (slice fanoQuery 1 a) 2 b)).1 = true := by
  decide +kernel

theorem fano_cells_inconsistent : ∀ a b : Bool, XORSAT.solve (cell fanoQuery 1 2 a b) = false := by
  decide +kernel

theorem fano_pair_dead : ¬ XORSAT.Satisfiable (atPair fanoQuery 1 2) := by
  intro live
  let ts := four (cell fanoQuery 1 2 false false) (cell fanoQuery 1 2 false true)
    (cell fanoQuery 1 2 true false) (cell fanoQuery 1 2 true true)
  have none : Support.hull ts = none := by
    apply (Support.hull_none ts).mpr
    intro a
    by_contra nz
    have impossible (x y : Bool) (on : (cell fanoQuery 1 2 x y).Holds a) : False := by
      have h := (XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩
      rw [fano_cells_inconsistent x y] at h
      cases h
    rcases (four_support ..).mp nz with ff | ft | tf | tt
    · exact impossible false false ff
    · exact impossible false true ft
    · exact impossible true false tf
    · exact impossible true true tt
  obtain ⟨a,fit⟩ := live
  have no : Envelope.impossible.Holds a := by
    change (Envelope.join ts).Holds a at fit
    simpa [Envelope.join,none] using fit
  exact Envelope.impossible_never a no

theorem fano_decided_at_two : decide fanoQuery = some false :=
  decide_rejects_pair (u := 1) (v := 2) (by decide +kernel) (by decide +kernel)
    (by decide) fano_pair_dead

#guard (Envelope.decide fanoQuery).isNone
#guard fanoQuery.2.distinctVars.all (fun v => same (single fanoQuery v) ([] : Equations))
#guard PairEnvelope.decide fanoQuery == some false

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.PairEnvelope.Controls
