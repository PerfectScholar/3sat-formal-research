import ResidualNAEQuadraticSignedBalancePrimitiveModFour

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open Feedback (State)
open CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective (base_divisor_poly)
open Gram (Vector Weight)
open ModFourDense (E)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ls := encVertices
private abbrev Ns := encList N
private abbrev W := encPair N I
private abbrev Ws := encList W
private abbrev S := Feedback.encState
private abbrev Bs := encBalances
private abbrev X := ModFourDense.encElem
private abbrev Xs := ModFourDense.encWord
private abbrev R := ModFourDense.encRow

theorem int_cast_poly : ComputableInPolyTime (fun z : Int=>(z:E)) I X := by
  let rem := intBin_mod' id' (const 4)
  let out := (beq rem (const 0)).ite (const (encOut:=X) 0)
    ((beq rem (const 1)).ite (const 1) ((beq rem (const 2)).ite (const 2) (const 3)))
  refine out.of_enc_eq ?_
  intro z
  rw [←ZMod.intCast_mod z 4]
  have opt : z%4=0∨z%4=1∨z%4=2∨z%4=3 := by omega
  rcases opt with h|h|h|h <;> simp [h]

theorem dense_poly : ComputableInPolyTime (fun p : List Nat×Vertices=>dense p.1 p.2)
    (encPair Ns Ls) Ws := by
  let J := encPair Ns Ls
  let v := snd J N
  let r := (fst J N).snd'
  exact mapWithInput (f:=fun (p : List Nat×Vertices) v=>(v,Gram.coefficient p.2 v))
    (fst Ns Ls) (v.prod (Gram.coefficient_poly.comp (r.prod v)))

theorem scale_poly : ComputableInPolyTime scale Ws N :=
  binary_max' (const 1) base_divisor_poly

theorem divide_poly : ComputableInPolyTime (fun p : Nat×Weight=>divide p.1 p.2)
    (encPair N W) W := by
  let src := snd N W
  exact src.fst'.prod (intBin_div' src.snd' (intBin_natCast.comp (fst N W)))

attribute [local irreducible] divide in
theorem primitive_poly : ComputableInPolyTime primitive Ws Ws :=
  mapWithInput (f:=fun (v : Vector) p=>divide (scale v) p) id'
    (divide_poly.comp ((scale_poly.comp (fst Ws W)).prod (snd Ws W)))

theorem weight_sum_poly : ComputableInPolyTime weightSum Ws I :=
  intBin_sum.comp (map (snd N I))

theorem row_poly : ComputableInPolyTime row Ws R := by
  let good := beq (intBin_mod' weight_sum_poly (const 2)) (const 0)
  let rhs := int_cast_poly.comp (intBin_div' weight_sum_poly (const 2))
  let coeffs := map (int_cast_poly.comp (snd N I))
  let out := ModFourDense.rowMk_poly.comp (coeffs.prod ((const (encOut:=Xs) []).prod rhs))
  let no := ModFourDense.rowMk_poly.comp ((map (const (encIn:=W) (encOut:=X) 0)).prod
    ((const (encOut:=Xs) []).prod (const (encOut:=X) 1)))
  refine (good.ite out no).of_enc_eq ?_
  intro v
  simp [row,Function.comp_def]

theorem encode_row_poly : ComputableInPolyTime (fun p : List Nat×Vertices=>encodeRow p.1 p.2)
    (encPair Ns Ls) R := row_poly.comp (primitive_poly.comp dense_poly)

attribute [local irreducible] encodeRow ModFour.columns ModFour.rows in
theorem compile_poly : ComputableInPolyTime compile S ModFourDense.encInput := by
  let J := encPair Ns Bs
  let ns := (fst J Ls).fst'
  let r := snd J Ls
  let encoded := mapWithInput (f:=fun (p : List Nat×Balances) r=>encodeRow p.1 r)
    (snd Ns Bs) (encode_row_poly.comp (ns.prod r))
  exact ModFourDense.inputMk_poly.comp (((length_list N).comp ModFour.columns_poly).prod
    (encoded.comp (ModFour.columns_poly.prod ModFour.rows_poly)))

theorem consistent_poly : ComputableInPolyTime consistent S B :=
  ModFourDense.decide_poly.comp compile_poly

#print axioms scale_poly
#print axioms primitive_poly
#print axioms row_poly
#print axioms compile_poly
#print axioms consistent_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrimitiveModFour
