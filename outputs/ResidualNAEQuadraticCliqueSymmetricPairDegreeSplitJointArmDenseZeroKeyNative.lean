import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseZeroKey
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeNative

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

theorem smaller_radius_poly :
    ComputableInPolyTime (fun p : List Int×Nat=>smallerRadius p.1 p.2) (encPair Is N) N := by
  let Q := encPair Is N
  let k := (fst Q I).snd'
  let w := intBin_natAbs.comp (snd Q I)
  exact field_limit_poly.comp (filterWithInput (test := fun (p : List Int×Nat) (w : Int)=>decide (w.natAbs<p.2))
    (fst Is N) (binary_lt' w k))

theorem dense_ternary_check_poly : ComputableInPolyTime denseTernaryCheck Is B := by
  let ws := fst Is I
  let w := intBin_natAbs.comp (snd Is I)
  let r := smaller_radius_poly.comp (ws.prod w)
  let limit := binary_add' (binary_mul' (const (encOut:=N) 2) r) (const 1)
  exact allWithInput (test := fun (ws : List Int) (w : Int)=>decide (w.natAbs≤2*smallerRadius ws w.natAbs+1))
    (id' (encIn:=Is)) (binary_le' w limit)

theorem zero_key_rows_poly : ComputableInPolyTime zeroKeyRows Vs Vs := by
  exact filterWithInput (test := fun (_ : List JointPoint) (v : JointPoint)=>v.1==0)
    (id' (encIn:=Vs)) (beq (snd Vs V).fst' (const 0))

theorem nonzero_key_rows_poly : ComputableInPolyTime nonzeroKeyRows Vs Vs := by
  exact filterWithInput (test := fun (_ : List JointPoint) (v : JointPoint)=>!(v.1==0))
    (id' (encIn:=Vs)) (bool_not.comp (beq (snd Vs V).fst' (const 0)))

theorem dense_zero_key_summary_poly :
    ComputableInPolyTime denseZeroKeySummary Vs (encOption (encPair N Vs)) := by
  let ws := (map (snd I I)).comp zero_key_rows_poly
  let pass := dense_ternary_check_poly.comp ws
  let state := (field_limit_poly.comp ws).prod nonzero_key_rows_poly
  exact pass.ite ((optionSome (encPair N Vs)).comp state) (const none)

#print axioms smaller_radius_poly
#print axioms dense_ternary_check_poly
#print axioms dense_zero_key_summary_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
