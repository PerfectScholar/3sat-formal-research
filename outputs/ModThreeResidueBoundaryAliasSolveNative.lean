import ModThreeResidueBoundaryAliasNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000
set_option maxRecDepth 20600
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
private abbrev U := encUnary
private abbrev CE := encCell
private abbrev CS := encList CE
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev K := encPair N (encPair N E)
private abbrev I := encFinEnum (Fin 3)
private abbrev SmallLit := encPair I B
private abbrev SmallRow := encList SmallLit
private abbrev SmallCNF := encList SmallRow

private theorem x_poly : ComputableInPolyTime Cell.x CE N := by fun_prop
private theorem y_poly : ComputableInPolyTime Cell.y CE N := by fun_prop
private theorem z_poly : ComputableInPolyTime Cell.z CE N := by fun_prop
private theorem p_poly : ComputableInPolyTime Cell.pole CE E := by fun_prop

theorem pair_rows_poly :
    ComputableInPolyTime (fun a : Nat × Nat × F => pairRows a.1 a.2.1 a.2.2) K C := by
  let x := fst N (encPair N E)
  let y := (snd N (encPair N E)).fst'
  let p := (snd N (encPair N E)).snd'
  let r (s t : Bool) := cons' (x.prod (const (encOut := B) s)) (cons' (y.prod (const (encOut := B) t)) (const []))
  let two := cons' (r true true) (cons' (r false false) (const []))
  let one (s t : Bool) := cons' (r s t) (const [])
  exact (beq p (const 0)).ite two ((beq p (const 1)).ite (one true false) (one false true))

private theorem trivial_poly : ComputableInPolyTime trivial E C := .of_finite _

private theorem pick_port_poly :
    ComputableInPolyTime (fun a : Cell × Fin 3 => pickPort a.1 a.2) (encPair CE I) N := by
  let c := fst CE I
  let i := snd CE I
  exact (beq i (const 0)).ite (x_poly.comp c)
    ((beq i (const 1)).ite (y_poly.comp c) (z_poly.comp c))

attribute [local irreducible] pickPort in
private theorem ordinary_poly : ComputableInPolyTime ordinary CE C := by
  have sourcePoly : ComputableInPolyTime source E SmallCNF := .of_finite _
  let c := fst CE SmallLit
  let l := snd CE SmallLit
  have lit : ComputableInPolyTime (fun a : Cell × Literal (Fin 3) => (pickPort a.1 a.2.1,a.2.2))
      (encPair CE SmallLit) L := (pick_port_poly.comp (c.prod l.fst')).prod l.snd'
  have row : ComputableInPolyTime (fun a : Cell × Clause (Fin 3) => a.2.relabel (pickPort a.1))
      (encPair CE SmallRow) R := mapWith lit (fst CE SmallRow) (snd CE SmallRow)
  exact mapWith row id' (sourcePoly.comp p_poly)

attribute [local irreducible] pairRows ordinary trivial in
theorem emit_poly : ComputableInPolyTime emit CE C := by
  let left := beq x_poly y_poly
  let across := beq x_poly z_poly
  let right := beq y_poly z_poly
  let xz := pair_rows_poly.comp (x_poly.prod (z_poly.prod p_poly))
  let xy := pair_rows_poly.comp (x_poly.prod (y_poly.prod p_poly))
  let yx := pair_rows_poly.comp (y_poly.prod (x_poly.prod p_poly))
  exact left.ite (across.ite (trivial_poly.comp p_poly) xz)
    (across.ite xy (right.ite yx ordinary_poly))

attribute [local irreducible] normalize emit in
theorem residual_poly : ComputableInPolyTime residual CS C :=
  flatMapWithInput (encIn := CS) (encA := CE) (encB := R)
    (f := fun (_ : List Cell) c => emit c) normalize_poly (emit_poly.comp (snd CS CE))

private theorem narrow_poly : ComputableInPolyTime narrow C B := by
  have row : ComputableInPolyTime (fun c : Clause Nat => Decidable.decide (c.length ≤ 2)) R B :=
    unary_le' (length_list L) (const (encOut := U) 2)
  exact allWithInput (encIn := C) (encA := R)
    (test := fun (_ : CNF Nat) (c : Clause Nat) => Decidable.decide (c.length ≤ 2))
    id' (row.comp (snd C R))

theorem decide_binary_poly : ComputableInPolyTime decideBinary C (encOption B) :=
  narrow_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem solve_poly : ComputableInPolyTime solve CS (encOption B) :=
  decide_binary_poly.comp residual_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias
