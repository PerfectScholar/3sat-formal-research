import ModThreePairMasksSolve
import ModThreeCoordinateMasksNative

namespace CanonicalResidual.ModThreeDense.PairMasks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signatures
open CoordinateMasks (active activeSupport_poly coordinates coordinateTable_poly)

private abbrev E := encElem
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair E U
private abbrev S := encList P
private abbrev O := encOption B
private abbrev Q := encPair encRow P
private abbrev D := encPair B B
private abbrev T := encPair encRow (encPair P P)

set_option maxHeartbeats 1650000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private theorem constantRows_poly : ComputableInPolyTime constantRows encRow C := by
  have zeroBad : ComputableInPolyTime (fun x : F => -x == 2) E B := .of_finite _
  exact (zeroBad.comp rowRhs_poly).ite (const [[]]) (const [])

private theorem unaryRows_poly :
    ComputableInPolyTime (fun p : Row × (F × Nat) => unaryRows p.1 p.2) Q C := by
  let ctx := fst Q B
  let d := snd Q B
  have bad : ComputableInPolyTime (fun p : F × Bool × F => p.1 * bit p.2.1 - p.2.2 == 2)
      (encPair E (encPair B E)) B := .of_finite _
  let args := ctx.snd'.fst'.prod (d.prod (rowRhs_poly.comp ctx.fst'))
  have denied : ComputableInPolyTime (fun p : Row × (F × Nat) =>
      bits.filter fun b => p.2.1 * bit b - p.1.rhs == 2) Q (encList B) :=
    filterWithInput (const bits) (bad.comp args)
  let lit := (unary_to_binary.comp ctx.snd'.snd').prod (bool_not.comp d)
  exact mapWithInput (f := fun p b => [(p.2.2,!b)]) denied (cons' lit (const []))

private theorem binaryRows_poly :
    ComputableInPolyTime (fun p : Row × (F × Nat) × (F × Nat) => binaryRows p.1 p.2.1 p.2.2) T C := by
  let ctx := fst T D
  let d := snd T D
  have bad : ComputableInPolyTime
      (fun p : F × Bool × F × Bool × F => p.1 * bit p.2.1 + p.2.2.1 * bit p.2.2.2.1 - p.2.2.2.2 == 2)
      (encPair E (encPair B (encPair E (encPair B E)))) B := .of_finite _
  let val := rowRhs_poly.comp ctx.fst'
  let args := ctx.snd'.fst'.fst'.prod (d.fst'.prod (ctx.snd'.snd'.fst'.prod (d.snd'.prod val)))
  have denied : ComputableInPolyTime (fun p : Row × (F × Nat) × (F × Nat) =>
      pairs.filter fun b => p.2.1.1 * bit b.1 + p.2.2.1 * bit b.2 - p.1.rhs == 2) T (encList D) :=
    filterWithInput (const pairs) (bad.comp args)
  let left := (unary_to_binary.comp ctx.snd'.fst'.snd').prod (bool_not.comp d.fst')
  let right := (unary_to_binary.comp ctx.snd'.snd'.snd').prod (bool_not.comp d.snd')
  exact mapWithInput (f := fun p b => [(p.2.1.2,!b.1),(p.2.2.2,!b.2)])
    denied (cons' left (cons' right (const [])))

theorem rowsFor_poly : ComputableInPolyTime rowsFor encRow C := by
  let len := (length_list P).comp activeSupport_poly
  let first := (listGetDWithInput activeSupport_poly (const (encOut := U) 0) (0,0))
  let second := (listGetDWithInput activeSupport_poly (const (encOut := U) 1) (0,0))
  let unary := unaryRows_poly.comp (id'.prod first)
  let binary := binaryRows_poly.comp (id'.prod (first.prod second))
  let machine := (beq len (const (encOut := U) 0)).ite constantRows_poly
    ((beq len (const (encOut := U) 1)).ite unary ((beq len (const (encOut := U) 2)).ite binary (const [])))
  refine machine.of_enc_eq (fun r => ?_)
  change C (rowsFor r) = C
    (if (active r.coeffs 0).length == 0 then constantRows r
    else if (active r.coeffs 0).length == 1 then unaryRows r ((active r.coeffs 0).getD 0 (0,0))
    else if (active r.coeffs 0).length == 2 then binaryRows r
      ((active r.coeffs 0).getD 0 (0,0)) ((active r.coeffs 0).getD 1 (0,0)) else [])
  cases h : active r.coeffs 0 with
  | nil => simp [h,rowsFor]
  | cons u us =>
    rcases us with _ | ⟨v,_ | ⟨w,ws⟩⟩ <;> simp [h,rowsFor]

theorem build_poly : ComputableInPolyTime build encSystem (encOption C) := by
  have one : ComputableInPolyTime available encRow B :=
    unary_le' ((length_list P).comp activeSupport_poly) (const 2)
  have ready : ComputableInPolyTime (fun rows : System => rows.all available) encSystem B :=
    allWithInput (test := fun (_ : System) r => available r) id' (one.comp (snd encSystem encRow))
  let body := flatMapWithInput (f := fun (_ : System) r => rowsFor r) id'
    (rowsFor_poly.comp (snd encSystem encRow))
  exact ready.ite ((optionSome C).comp body) (const none)

theorem verdict_poly : ComputableInPolyTime verdict encSystem O := by
  have route := optionElimWithInput (body := fun (_ : System) f => some (TwoSAT.solve f))
    build_poly (const none) ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd encSystem C)))
  exact route.of_enc_eq (fun r => by cases h : build r <;> simp [verdict,h])

theorem solve_poly : ComputableInPolyTime solve encInput O := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput encSystem := by fun_prop
  let head := fst encInput encTrace
  let ps := snd encInput encTrace
  let forms := coordinateTable_poly.comp ((width.comp head).prod ps)
  let inner := optionElimWithInput (body := fun (q : Input) ps => verdict (coordinates q.width ps))
    prepare_poly (const (some false)) (verdict_poly.comp forms)
  have check : ComputableInPolyTime (fun p : Input × Row => p.2.coeffs.length == p.1.width)
      (encPair encInput encRow) B :=
    beq ((length_list E).comp (rowCoeffs_poly.comp (snd encInput encRow))) (width.comp (fst encInput encRow))
  have okay : ComputableInPolyTime checks encInput B :=
    allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width) rows check
  exact okay.ite inner (const none)

end CanonicalResidual.ModThreeDense.PairMasks

