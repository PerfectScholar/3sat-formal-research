import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelon

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped RatTable
open Gram (Vector Weight)
open Direction (encVector)
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime RatTable.enc

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev R := encRat
private abbrev Rs := encList R
private abbrev Is := encList I
private abbrev Ns := encList N
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev M := RatTable.enc
private abbrev P := encPair Ns M

theorem row_denom_poly : ComputableInPolyTime rowDenomProd Rs N := by
  exact (binary_prod.comp (map rat_den)).of_enc_eq (fun r=>by
    change N (rowDenomProd r)=N (r.map Rat.den).prod
    rw [rowDenomProd,List.prod_eq_foldl,List.foldl_map])

attribute [local irreducible] rowDenomProd in
theorem clear_row_poly : ComputableInPolyTime clearRow Rs Is := by
  let d := row_denom_poly.comp (fst Rs R)
  let q := snd Rs R
  let factor := intBin_natCast.comp (binary_div' d (rat_den.comp q))
  have hmul : ComputableInPolyTime (fun p : List ℚ×ℚ=>p.2.num*Int.ofNat (rowDenomProd p.1/p.2.den)) (encPair Rs R) I :=
    intBin_mul' (rat_num.comp q) factor
  exact mapWithInput (f:=fun (r : List ℚ) q=>q.num*Int.ofNat (rowDenomProd r/q.den)) id' hmul

attribute [local irreducible] clearRow in
theorem primitive_row_poly : ComputableInPolyTime (fun p : List Nat×List ℚ=>primitiveRow p.1 p.2) (encPair Ns Rs) V :=
  PrimitiveModFour.primitive_poly.comp ((zip N I).comp ((fst Ns Rs).prod (clear_row_poly.comp (snd Ns Rs))))

theorem normalized_poly : ComputableInPolyTime (fun p : RatTable×Nat=>normalizedRatRow p.1 p.2) (encPair M U) Rs := by
  have js : ComputableInPolyTime (fun p : RatTable×Nat=>List.range p.1.numCols) (encPair M U) (encList U) :=
    unary_range' (by fun_prop)
  have cell : ComputableInPolyTime (fun p : (RatTable×Nat)×Nat=>p.1.1.entry p.1.2 p.2)
      (encPair (encPair M U) U) R := by
    unfold Cslib.RowTable.entry
    fun_prop
  exact mapWithInput (f:=fun (p : RatTable×Nat) j=>p.1.entry p.2 j) js cell

theorem rational_table_poly : ComputableInPolyTime rationalTable Vs M :=
  ratRref_computableInPolyTime.comp table_poly

attribute [local irreducible] ratRref normalizedRatRow primitiveRow in
theorem rows_poly : ComputableInPolyTime rows Vs Vs := by
  let stage := names_poly.prod rational_table_poly
  have indices : ComputableInPolyTime (fun p : List Nat×RatTable=>List.range p.2.numRows) P (encList U) :=
    unary_range' (by fun_prop)
  let ctx := fst P U
  let i := snd P U
  let row := primitive_row_poly.comp (ctx.fst'.prod (normalized_poly.comp (ctx.snd'.prod i)))
  exact (mapWithInput (f:=fun (p : List Nat×RatTable) i=>primitiveRow p.1 (normalizedRatRow p.2 i))
    indices row).comp stage

attribute [local irreducible] rows in
theorem augment_poly : ComputableInPolyTime augment Vs Vs := listAppend' id' rows_poly

#print axioms row_denom_poly
#print axioms clear_row_poly
#print axioms primitive_row_poly
#print axioms normalized_poly
#print axioms rows_poly
#print axioms augment_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon


