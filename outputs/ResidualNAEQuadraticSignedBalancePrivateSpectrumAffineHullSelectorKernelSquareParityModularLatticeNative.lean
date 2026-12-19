import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeRestriction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped RatTable LinearSystemInput LinearSolveResult
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime RatTable.enc

abbrev Query := Nat×Rows
abbrev Src := encPair U Rs
private abbrev DU := encPair Src U
private abbrev Qr := encRat
private abbrev Qrs := encList Qr
private abbrev Qrss := encList Qrs

attribute [local irreducible] coeff in
theorem columns_poly : ComputableInPolyTime (fun p : Query=>columns p.1 p.2) Src Rs := by
  let q := fst DU R
  let r := snd DU R
  let col := mapWithInput (f:=fun (p : Query×Nat) r=>coeff r p.2)
    (fst Src U).snd' (coeff_poly.comp (r.prod q.snd'))
  let row := col.prod (const (encOut:=I) 0)
  exact mapWithInput (f:=fun (p : Query) i=>(p.2.map (fun r=>coeff r i),0))
    (unary_range' (fst U Rs)) row

attribute [local irreducible] columns Precision.denominator in
theorem divisor_poly : ComputableInPolyTime (fun p : Query=>divisor p.1 p.2) Src I :=
  intBin_natCast.comp (Precision.denominator_poly.comp (((length_list R).comp (snd U Rs)).prod columns_poly))

attribute [local irreducible] coeff in
theorem rational_input_poly : ComputableInPolyTime (fun p : Query=>rationalInput p.1 p.2) Src LinearSystemInput.enc := by
  let n := fst U Rs
  let m := (length_list R).comp (snd U Rs)
  let q := fst DU U
  let i := q.snd'
  let j := snd DU U
  let r := listGetDWithInput q.fst'.snd' i (([],0):Row)
  let cell := rat_intCast.comp (coeff_poly.comp (r.prod j))
  have row : ComputableInPolyTime (fun p : Query×Nat=>(List.range p.1.1).map
      (fun j=>(coeff (p.1.2.getD p.2 ([],0)) j:ℚ))) DU Qrs :=
    mapWithInput (f:=fun (p : Query×Nat) (j : Nat)=>(coeff (p.1.2.getD p.2 ([],0)) j:ℚ))
      (unary_range' (n.comp (fst Src U))) cell
  have grid : ComputableInPolyTime (fun p : Query=>(List.range p.2.length).map fun i=>
      (List.range p.1).map fun j=>(coeff (p.2.getD i ([],0)) j:ℚ)) Src Qrss :=
    mapWithInput (f:=fun (p : Query) (i : Nat)=>(List.range p.1).map fun j=>(coeff (p.2.getD i ([],0)) j:ℚ))
      (unary_range' m) row
  have matrix : ComputableInPolyTime (fun p : Query=>RowTable.tabulate p.2.length p.1
      (fun i j=>(coeff (p.2.getD i ([],0)) j:ℚ))) Src RatTable.enc :=
    RatTable.enc_mk_polyTime m n grid
  have rhs : ComputableInPolyTime (fun p : Query=>p.2.map (fun r=>(r.2:ℚ))) Src Qrs :=
    mapWithInput (f:=fun (_ : Query) r=>(r.2:ℚ)) (snd U Rs) (rat_intCast.comp (snd Src R).snd')
  unfold rationalInput
  fun_prop

attribute [local irreducible] rationalInput in
theorem rational_check_poly : ComputableInPolyTime (fun p : Query=>rationalCheck p.1 p.2) Src encBool := by
  have sol : ComputableInPolyTime LinearSolveResult.solution LinearSolveResult.enc (encOption Qrs) := by fun_prop
  exact optionIsSome (sol.comp (ratSolve_computableInPolyTime.comp rational_input_poly))

abbrev ScaleInput := Nat×Int×Row
abbrev Scale := encPair U (encPair I R)

attribute [local irreducible] coeff in
theorem scale_row_poly : ComputableInPolyTime (fun p : ScaleInput=>scaleRow p.1 p.2.1 p.2.2) Scale R := by
  let q := fst Scale U
  let i := snd Scale U
  let cell := intBin_mul' q.snd'.fst' (coeff_poly.comp (q.snd'.snd'.prod i))
  let values := mapWithInput (f:=fun (p : ScaleInput) i=>p.2.1*coeff p.2.2 i)
    (unary_range' (fst U (encPair I R))) cell
  let r := snd U (encPair I R)
  exact values.prod (intBin_mul' r.fst' r.snd'.snd')

abbrev JoinInput := Nat×Rows×Rows
abbrev EJ := encPair U (encPair Rs Rs)
private abbrev SD := encPair U (encPair I Rs)

attribute [local irreducible] divisor scaleRow in
theorem join_poly : ComputableInPolyTime (fun p : JoinInput=>joinRows p.1 p.2.1 p.2.2) EJ Rs := by
  let n := fst U (encPair Rs Rs)
  let rs := (snd U (encPair Rs Rs)).fst'
  let cs := (snd U (encPair Rs Rs)).snd'
  let d := divisor_poly.comp (n.prod rs)
  let prepared := (n.prod (d.prod cs)).prod rs
  let src := fst SD R
  let r := snd SD R
  let scaled := mapWithInput (f:=fun (p : Nat×Int×Rows) r=>scaleRow p.1 p.2.1 r)
    (snd U (encPair I Rs)).snd' (scale_row_poly.comp (src.fst'.prod (src.snd'.fst'.prod r)))
  exact (listAppend' (snd SD Rs) (scaled.comp (fst SD Rs))).comp prepared

abbrev RestrictedInput := Nat×Rows×Rows×Int
abbrev ER := encPair U (encPair Rs (encPair Rs I))

attribute [local irreducible] rationalCheck solve divisor joinRows in
theorem restricted_solve_poly : ComputableInPolyTime (fun p : RestrictedInput=>restrictedSolve p.1 p.2.1 p.2.2.1 p.2.2.2) ER encBool := by
  let n := fst U (encPair Rs (encPair Rs I))
  let p := snd U (encPair Rs (encPair Rs I))
  let rs := p.fst'
  let cs := p.snd'.fst'
  let k := p.snd'.snd'
  let base := n.prod rs
  let ratOk := rational_check_poly.comp base
  let modulus := intBin_mul' k (divisor_poly.comp base)
  let rows := join_poly.comp (n.prod (rs.prod cs))
  let modularOk := solve_poly.comp (n.prod (modulus.prod rows))
  exact ((intBin_lt' (const 0) k).ite (bool_and' ratOk modularOk) (const false)).of_enc_eq
    (fun p=>by simp [restrictedSolve])

attribute [local irreducible] restrictedSolve in
theorem integer_solve_poly : ComputableInPolyTime (fun p : Query=>integerSolve p.1 p.2) Src encBool :=
  restricted_solve_poly.comp ((fst U Rs).prod ((snd U Rs).prod ((const (encOut:=Rs) ([]:Rows)).prod (const (1:Int)))))

#print axioms columns_poly
#print axioms divisor_poly
#print axioms rational_input_poly
#print axioms rational_check_poly
#print axioms scale_row_poly
#print axioms join_poly
#print axioms restricted_solve_poly
#print axioms integer_solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

