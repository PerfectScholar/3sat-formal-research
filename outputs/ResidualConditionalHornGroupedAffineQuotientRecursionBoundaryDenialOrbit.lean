import ResidualAffineDenialOrbitCNFIncidenceNative
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundarySlackClosure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryDenialOrbit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.PhaseJoin
open CanonicalResidual.AffinePrivateDenialPair

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000
attribute [local irreducible] SlackClosure.sat

def cover (f : Rows) : Option Bool := AffineDenialOrbit.CNFIncidence.runCNF f

theorem cover_eq_previous (f : Rows) : cover f = AffineDenialOrbit.run (BranchHullExit.encode (f,[])) := by
  rw [cover,AffineDenialOrbit.CNFIncidence.runCNF_eq]
  simp [BranchHullExit.encode,AffineCoverSlackHull.Closure.Padding.query]

theorem cover_exact {f : Rows} {b : Bool} (hit : cover f = some b) :
    b = true ↔ f.Satisfiable :=
  AffineDenialOrbit.CNFIncidence.runCNF_exact hit

theorem cover_poly : ComputableInPolyTime cover encCNF (encOption encBool) :=
  AffineDenialOrbit.CNFIncidence.runCNF_poly

def direct (f : Rows) : Option Bool := (SlackClosure.sat f).orElse fun _ => cover f

theorem direct_sound : Sound direct := by
  intro f b hit
  cases prior : SlackClosure.sat f with
  | none => exact cover_exact (by simpa only [direct,prior,Option.orElse_none] using hit)
  | some v => exact SlackClosure.sat_exact (by simpa only [direct,prior,Option.orElse_some] using hit)

theorem direct_poly : ComputableInPolyTime direct encCNF (encOption encBool) := by
  let folded := optionElimWithInput (body := fun (_ : Rows) v => some v)
    SlackClosure.sat_poly cover_poly ((optionSome encBool).comp (snd encCNF encBool))
  refine folded.of_enc_eq ?_
  intro f
  unfold direct
  cases SlackClosure.sat f <;> rfl

def run : Nat → Rows → Option Bool := BoundaryQuartetParity.runUsing direct

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := BoundaryQuartetParity.runUsing_exact direct_sound hit

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  BoundaryQuartetParity.runUsing_poly direct_poly n

#print axioms cover_eq_previous
#print axioms cover_exact
#print axioms cover_poly
#print axioms direct_sound
#print axioms direct_poly
#print axioms run_exact
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryDenialOrbit
