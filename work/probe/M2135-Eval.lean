import ResidualAffineDenialOrbitTwoKernelsControls
import ResidualAffineCoverSlackClosureAgenda

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels.Controls (crossed)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

def rawCrossed (missing : Bool) : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)]] ++
    [false,true].flatMap (fun z =>
      [[(0,!(false+z)),(1,!(missing+z)),(2,!z)],
       [(0,!(true+z)),(1,!(!missing+z)),(2,!z)]])

theorem raw_width (missing : Bool) : ∀ c ∈ rawCrossed missing,c.length ≤ 3 := by
  simp [rawCrossed]

/-- info: (some true, some false, some true, some false) -/
#guard_msgs in
#eval (cover ([],(crossed true).2),cover ([],(crossed false).2),
  cover (rawCrossed true,[]),cover (rawCrossed false,[]))
