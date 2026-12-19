import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernel
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachAlignNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (encVector)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := encRat
private abbrev W := encList R
private abbrev Ws := encList W
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev T := encPair Vs Ns
private abbrev K := encPair Ws (encPair U U)
private abbrev L := encPair K (encPair R R)
private abbrev P := encPair Ws U

theorem names_poly : ComputableInPolyTime names Vs Ns := by
  exact ((AutarkyProfile.dedup_poly N).comp ((flatten N).comp (map TallyProject.names_poly))).of_enc_eq
    (fun vs=>by simp [names,List.flatMap_def])

theorem table_poly : ComputableInPolyTime table Vs RatTable.enc := by
  let ctx := fst T V
  let r := snd T V
  let v := fst (encPair T V) N
  let x := snd (encPair T V) N
  let cell := rat_intCast.comp (JointReach.coeff_poly.comp (v.snd'.prod x))
  let row := mapWithInput (f:=fun (p : (System×List Nat)×Vector) x=>(JointReach.coeffAt p.2 x:ℚ))
    ctx.snd' cell
  let rows := mapWithInput (f:=fun (p : System×List Nat) v=>p.2.map fun x=>(JointReach.coeffAt v x:ℚ)) (fst Vs Ns) row
  let nr := (length_list V).comp (fst Vs Ns)
  let nc := (length_list N).comp (snd Vs Ns)
  exact (RatTable.enc_mk_polyTime nr nc rows).comp (id'.prod names_poly)

theorem basis_poly : ComputableInPolyTime basis Vs Ws :=
  ratKernelBasis_computableInPolyTime.comp table_poly

theorem coord_poly : ComputableInPolyTime (fun p : List ℚ×Nat=>coord p.1 p.2) (encPair W U) R :=
  listGetDWithInput (fst W U) (snd W U) 0

theorem relation_poly : ComputableInPolyTime (fun p : (Words×Nat×Nat)×(ℚ×ℚ)=>linearRelation p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) L B := by
  let ctx := fst L W
  let w := snd L W
  let a := coord_poly.comp (w.prod ctx.fst'.snd'.fst')
  let b := coord_poly.comp (w.prod ctx.fst'.snd'.snd')
  let eq := beq (rat_mul' ctx.snd'.fst' a) (rat_mul' ctx.snd'.snd' b)
  exact allWithInput (test:=fun (p : (Words×Nat×Nat)×(ℚ×ℚ)) w=>
    p.2.1*coord w p.1.2.1 == p.2.2*coord w p.1.2.2) (fst K (encPair R R)).fst' eq

theorem same_poly : ComputableInPolyTime (fun p : Words×Nat×Nat=>same p.1 p.2.1 p.2.2) K B :=
  relation_poly.comp ((id' (encIn:=K)).prod ((const (encOut:=R) 1).prod (const (encOut:=R) 1)))

theorem opposite_poly : ComputableInPolyTime (fun p : Words×Nat×Nat=>opposite p.1 p.2.1 p.2.2) K B :=
  relation_poly.comp ((id' (encIn:=K)).prod ((const (encOut:=R) 1).prod (const (encOut:=R) (-1))))

theorem zero_column_poly : ComputableInPolyTime (fun p : Words×Nat=>zeroColumn p.1 p.2) P B :=
  allWithInput (test:=fun (p : Words×Nat) w=>coord w p.2==0) (fst Ws U)
    (beq (coord_poly.comp ((snd P W).prod (fst P W).snd')) (const 0))

attribute [local irreducible] linearRelation in
theorem bad_pair_poly : ComputableInPolyTime (fun p : Words×Nat×Nat=>badPair p.1 p.2.1 p.2.2) K B := by
  let ctx := fst K W
  let w := snd K W
  let a := coord_poly.comp (w.prod ctx.snd'.fst')
  let b := coord_poly.comp (w.prod ctx.snd'.snd')
  let unequal := bool_not.comp (beq a b)
  let unopposed := bool_not.comp (beq a (rat_neg.comp b))
  let rel := relation_poly.comp (ctx.prod (b.prod a))
  exact anyWithInput (test:=fun (p : Words×Nat×Nat) w=>
    !(coord w p.2.1==coord w p.2.2) && !(coord w p.2.1== -(coord w p.2.2)) &&
      linearRelation p.1 p.2.1 p.2.2 (coord w p.2.2) (coord w p.2.1))
    (fst Ws (encPair U U)) (bool_and' (bool_and' unequal unopposed) rel)

attribute [local irreducible] badPair zeroColumn in
theorem bad_poly : ComputableInPolyTime (fun p : Words×Nat=>bad p.1 p.2) P B := by
  let A := encPair P U
  let ctx := fst A U
  let j := snd A U
  let pair := bad_pair_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod j))
  let pairs := anyWithInput (test:=fun (p : (Words×Nat)×Nat) j=>badPair p.1.1 p.2 j)
    (unary_range' (fst P U).snd') pair
  let zero := zero_column_poly.comp ((fst P U).fst'.prod (snd P U))
  exact anyWithInput (test:=fun (p : Words×Nat) i=>zeroColumn p.1 i || (List.range p.2).any (badPair p.1 i))
    (unary_range' (snd Ws U)) (bool_or' zero pairs)

#print axioms names_poly
#print axioms table_poly
#print axioms basis_poly
#print axioms relation_poly
#print axioms bad_pair_poly
#print axioms bad_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

