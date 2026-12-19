import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseZeroKey
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseZeroKeyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev Ns := encList N

theorem dense_failure_magnitudes_poly : ComputableInPolyTime denseFailureMagnitudes Is Ns := by
  let ws := fst Is I
  let w := intBin_natAbs.comp (snd Is I)
  let r := smaller_radius_poly.comp (ws.prod w)
  let limit := binary_add' (binary_mul' (const (encOut:=N) 2) r) (const 1)
  let bad := filterWithInput (test := fun (ws : List Int) (w : Int)=>decide (2*smallerRadius ws w.natAbs+1<w.natAbs))
    (id' (encIn:=Is)) (binary_lt' limit w)
  exact (map intBin_natAbs).comp bad

theorem dense_initial_member_poly :
    ComputableInPolyTime (fun p : List Nat×Int=>denseInitialMember p.1 p.2) (encPair Ns I) B := by
  let Q := encPair Ns I
  let w := intBin_natAbs.comp (fst Q N).snd'
  let k := snd Q N
  exact allWithInput (test := fun (p : List Nat×Int) (k : Nat)=>decide (p.2.natAbs<k))
    (fst Ns I) (binary_lt' w k)

theorem dense_initial_weights_poly : ComputableInPolyTime denseInitialWeights Is Is := by
  let bad := dense_failure_magnitudes_poly.comp (fst Is I)
  let w := snd Is I
  exact filterWithInput (test := fun (ws : List Int) (w : Int)=>denseInitialMember (denseFailureMagnitudes ws) w)
    (id' (encIn:=Is)) (dense_initial_member_poly.comp (bad.prod w))

theorem partial_dense_zero_key_test_poly :
    ComputableInPolyTime (fun p : List Nat×JointPoint=>partialDenseZeroKeyTest p.1 p.2) (encPair Ns V) B := by
  let v := snd Ns V
  let good := dense_initial_member_poly.comp ((fst Ns V).prod v.snd')
  exact bool_and' (beq v.fst' (const 0)) good

theorem partial_dense_zero_key_summary_poly :
    ComputableInPolyTime partialDenseZeroKeySummary Vs (encPair N Vs) := by
  let ws := (map (snd I I)).comp zero_key_rows_poly
  let bad := dense_failure_magnitudes_poly.comp ws
  let test := partial_dense_zero_key_test_poly.comp ((bad.comp (fst Vs V)).prod (snd Vs V))
  let chosen := filterWithInput (test := fun (vs : List JointPoint) (v : JointPoint)=>
      partialDenseZeroKeyTest (denseFailureMagnitudes ((zeroKeyRows vs).map Prod.snd)) v)
    (id' (encIn:=Vs)) test
  let rest := filterWithInput (test := fun (vs : List JointPoint) (v : JointPoint)=>
      !partialDenseZeroKeyTest (denseFailureMagnitudes ((zeroKeyRows vs).map Prod.snd)) v)
    (id' (encIn:=Vs)) (bool_not.comp test)
  exact (field_limit_poly.comp ((map (snd I I)).comp chosen)).prod rest

#print axioms dense_failure_magnitudes_poly
#print axioms dense_initial_weights_poly
#print axioms partial_dense_zero_key_summary_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
