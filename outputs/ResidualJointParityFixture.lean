import ResidualJointParityLower
import ResidualPrivateParityDiscovery
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.JointParityLower.Fixture

open Cslib.Logic.PL
open Cofactor.AffineHorn (Query)
open Cofactor.AffineHorn.JointParity (evaluate evaluateCNF)

private def coupled : Query := (family 3,names 3)

theorem joint_affine_rows_are_decided : PrivateParity.eligible (PrivateParity.collapse (family 3)) = none ∧
    evaluate (coupled,[visible 0 false,visible 1 true,visible 2 false]) = some false ∧
    evaluate (coupled,[visible 1 false,visible 1 true]) = some true := by
  decide +kernel

private def opposing : Query :=
  (([⟨[0,1],true⟩], [[(0,true),(3,true)],[(0,false),(4,true)]]),[0,1])

theorem contradictory_pins_are_detected : evaluate (opposing,[]) = some false ∧ evaluate (opposing,[3]) = some true := by
  decide +kernel

private def raw : Cofactor.HornBlock.Query :=
  (AffinePropagationBarrier.asCNF (family 3),names 3)

set_option maxHeartbeats 6000000 in
theorem from_raw_cnf : evaluateCNF (raw,[visible 0 false]) = some false ∧
    evaluateCNF (raw,[visible 2 false,visible 2 true]) = some true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.JointParityLower.Fixture

#print axioms CanonicalResidual.PhaseJoin.JointParityLower.Fixture.joint_affine_rows_are_decided
#print axioms CanonicalResidual.PhaseJoin.JointParityLower.Fixture.contradictory_pins_are_detected
#print axioms CanonicalResidual.PhaseJoin.JointParityLower.Fixture.from_raw_cnf
