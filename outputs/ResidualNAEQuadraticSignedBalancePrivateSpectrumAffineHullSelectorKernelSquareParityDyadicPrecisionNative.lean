import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecision

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped RatTable
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime RatTable.enc

abbrev Input := Nat×Rows
abbrev In := encPair U Rs
private abbrev M := RatTable.enc
private abbrev J := encPair U (encPair R U)
private abbrev T := encPair In U
private abbrev L := encPair T U
private abbrev RR := encRat
private abbrev RRs := encList RR

attribute [local irreducible] coeff in
theorem integer_cell_poly : ComputableInPolyTime (fun p : Nat×Row×Nat=>integerCell p.1 p.2.1 p.2.2) J I := by
  let n := fst U (encPair R U)
  let r := (snd U (encPair R U)).fst'
  let j := (snd U (encPair R U)).snd'
  exact ((unary_lt' j n).ite (coeff_poly.comp (r.prod j)) r.snd').of_enc_eq (fun p=>by simp [integerCell,Function.comp_apply])

attribute [local irreducible] integerCell in
theorem augmented_cell_poly : ComputableInPolyTime (fun p : ((Nat×Rows)×Nat)×Nat=>augmentedCell p.1.1.1 p.1.1.2 p.1.2 p.2) L RR := by
  let ctx := fst T U
  let j := snd T U
  let n := ctx.fst'.fst'
  let i := ctx.snd'
  let rows := ctx.fst'.snd'
  let row := listGetDWithInput rows i (([],0):Row)
  let width := unary_add' n (const 1)
  let cell := rat_intCast.comp (integer_cell_poly.comp (n.prod (row.prod j)))
  let identity := (beq (unary_sub' j width) i).ite (const (encOut:=RR) 1) (const 0)
  exact ((unary_lt' j width).ite cell identity).of_enc_eq (fun p=>by simp [augmentedCell,Function.comp_apply])

theorem augmented_table_poly : ComputableInPolyTime (fun p : Input=>augmentedTable p.1 p.2) In M := by
  let n := fst U Rs
  let m := (length_list R).comp (snd U Rs)
  let d := unary_add' (unary_add' n (const 1)) m
  let rowWidth := d.comp (fst In U)
  let one := mapWithInput (f:=fun (p : Input×Nat) j=>augmentedCell p.1.1 p.1.2 p.2 j)
    (unary_range' rowWidth) augmented_cell_poly
  let rows := mapWithInput (f:=fun (p : Input) i=>(List.range (p.1+1+p.2.length)).map fun j=>
    augmentedCell p.1 p.2 i j) (unary_range' m) one
  exact RatTable.enc_mk_polyTime m d rows

theorem reduced_table_poly : ComputableInPolyTime (fun p : Input=>reducedTable p.1 p.2) In M :=
  ratRref_computableInPolyTime.comp augmented_table_poly

theorem denominator_poly : ComputableInPolyTime (fun p : Input=>denominator p.1 p.2) In N := by
  have rows : ComputableInPolyTime (fun m : RatTable=>m.rows) M (encList RRs) := by fun_prop
  exact Echelon.row_denom_poly.comp ((flatten RR).comp (rows.comp reduced_table_poly))

attribute [local irreducible] denominator in
theorem precision_poly : ComputableInPolyTime (fun p : Input=>precision p.1 p.2) In U :=
  binary_size.comp denominator_poly

def completeBoard (n : Nat) (rs : Rows) := board n (precision n rs) rs

attribute [local irreducible] precision board in
theorem complete_board_poly : ComputableInPolyTime (fun p : Input=>completeBoard p.1 p.2) In G :=
  board_poly.comp ((fst U Rs).prod (precision_poly.prod (snd U Rs)))

#print axioms augmented_table_poly
#print axioms reduced_table_poly
#print axioms denominator_poly
#print axioms precision_poly
#print axioms complete_board_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision


