
import ResidualAffineDenialOrbitConditionalOverlapControls
import ResidualAffineCoverSlackClosureAgenda

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap.Controls (agreement)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

def rawAgreement (mixed : Bool) : CNF Nat :=
  [[(0,true)],[(1,true)],[(2,true)],[(0,true),(1,true),(2,!mixed)],[(0,false),(1,false),(2,mixed)]]

theorem raw_width (mixed : Bool) : ∀ c ∈ rawAgreement mixed, c.length ≤ 3 := by
  simp [rawAgreement]

/-- info: (some true, some false, some true, some false) -/
#guard_msgs in
#eval (cover ([],(agreement true).2),cover ([],(agreement false).2),
  cover (rawAgreement true,[]),cover (rawAgreement false,[]))
