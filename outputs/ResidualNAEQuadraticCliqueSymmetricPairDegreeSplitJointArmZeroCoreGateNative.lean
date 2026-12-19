import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroCoreGate
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxyModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev R := encList (encPair N N)
private abbrev A := encPair R Ds

theorem zero_core_gate_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>zeroCoreGate p.1 p.2) A B := by
  let rs := fst R Ds
  let radius := base_radius_poly.comp zero_block_poly
  let r := intBin_natCast.comp radius
  let value := signed_profile_poly.comp (rs.prod r)
  let head := (proxy_label_poly.comp (snd R Ds)).prod r
  let decision := monotone_head_check_poly.comp ((rs.prod head).prod core_block_poly)
  let yes := beq decision (const (some true))
  exact ((beq radius (const 0)).ite (const true)
    ((beq value (const 0)).ite yes (const false))).of_enc_eq (fun p=>by simp [zeroCoreGate])

#print axioms zero_core_gate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
