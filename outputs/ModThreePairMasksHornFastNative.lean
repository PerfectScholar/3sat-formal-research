import ModThreePairMasksHornFast
import ModThreePairMasksPrimeNative
import ModThreePairMasksContractNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (activeSupport_poly)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev O := encOption B

set_option maxHeartbeats 2200000
set_option maxRecDepth 16700
attribute [local irreducible] ComputableInPolyTime

private theorem support_poly : ComputableInPolyTime support encRow (encList U) :=
  (map (snd E U)).comp activeSupport_poly

theorem basePlus_poly : ComputableInPolyTime basePlus encRow E := by
  have weight : ComputableInPolyTime (fun c : F => c * bit (c == 2)) E E := .of_finite _
  have subtract : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encPair E E) E := .of_finite _
  let total := Contract.sum_poly.comp ((map (weight.comp (fst E U))).comp activeSupport_poly)
  exact subtract.comp (total.prod rowRhs_poly)

private theorem plusMask_poly : ComputableInPolyTime (fun p : Row × Nat => plusMask p.1 p.2)
    (encPair encRow U) B := by
  let elt := listGetDWithInput (rowCoeffs_poly.comp (fst encRow U)) (snd encRow U) 0
  exact beq elt (const 2)

private theorem pins_poly (flip : Bool) : ComputableInPolyTime (fun r => pins r flip) encRow C := by
  let i := snd encRow U
  let phased := plusMask_poly
  have cast : ComputableInPolyTime (fun p : Row × Nat => if flip then !plusMask p.1 p.2 else plusMask p.1 p.2)
      (encPair encRow U) B := by
    cases flip
    · exact phased
    · exact bool_not.comp phased
  exact mapWithInput (f := fun (r : Row) i => [(i,if flip then !plusMask r i else plusMask r i)])
    support_poly (cons' ((unary_to_binary.comp i).prod cast) (const []))

private theorem ternary_poly : ComputableInPolyTime ternary encRow C :=
  (beq basePlus_poly (const 0)).ite (pins_poly false)
    ((beq basePlus_poly (const 1)).ite (pins_poly true) (const [[]]))

theorem directRow_poly : ComputableInPolyTime directRow encRow C := by
  let len := (length_list U).comp support_poly
  let run := (unary_le' len (const 1)).ite (const [])
    ((beq len (const 2)).ite rowsFor_poly ((beq len (const 3)).ite ternary_poly (const [[]])))
  refine run.of_enc_eq ?_
  intro r
  simp only [Function.comp_apply,decide_eq_true_eq]
  apply congrArg (fun f : CNF Nat => C f)
  have shape (xs : List Nat) :
      (match xs with
        | [] | [_] => []
        | [_,_] => PairMasks.rowsFor r
        | [_,_,_] => ternary r
        | _ => [[]]) =
      (if xs.length ≤ 1 then [] else if xs.length == 2 then PairMasks.rowsFor r
       else if xs.length == 3 then ternary r else [[]]) := by
    rcases xs with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨l,ls⟩⟩⟩⟩ <;> simp
  exact shape (support r)

theorem directChecks_poly : ComputableInPolyTime directChecks S C :=
  flatMapWithInput (f := fun (_ : System) r => directRow r) id'
    (directRow_poly.comp (snd S encRow))

theorem paint_poly :
    ComputableInPolyTime (fun p : Clause Nat × CNF Nat => paint p.1 p.2) (encPair R C) C := by
  let q := encPair R C
  let rr := encPair R R
  let args := fst rr L
  let lit := snd rr L
  let code := (lit.fst'.prod (const (encOut := B) true))
  let bit := contains args.fst' code
  let sign := bit.ite (bool_not.comp lit.snd') lit.snd'
  have row : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => PolarityChange.row (maskOf p.1) p.2) rr R :=
    mapWithInput (snd R R) (lit.fst'.prod sign)
  exact mapWithInput (f := fun (p : Clause Nat × CNF Nat) r => PolarityChange.row (maskOf p.1) r)
    (snd R C) (row.comp ((fst q R).fst'.prod (snd q R)))

theorem zeroCheck_poly : ComputableInPolyTime zeroCheck C B := by
  have one : ComputableInPolyTime (fun c : Clause Nat => c.any (fun l => !l.2)) R B :=
    anyWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2) id'
      ((bool_not.comp (snd R L).snd').of_enc_eq (fun _ => rfl))
  exact allWithInput (test := fun (_ : CNF Nat) c => c.any (fun l => !l.2)) id'
    (one.comp (snd C R))

theorem fast_poly : ComputableInPolyTime fast S O := by
  let Q := encPair (encPair R C) S
  let q := fst (encPair R C) S
  let tested := zeroCheck_poly.comp (paint_poly.comp q)
  let compiled := compile_poly.comp (snd (encPair R C) S)
  let f := snd Q C
  let chosen := (fst Q C).fst'.fst'
  let verdict := HornSAT.computableInPolyTime_solve.comp (paint_poly.comp (chosen.prod f))
  let result := optionElimWithInput (body := fun (p : (Clause Nat × CNF Nat) × System) f =>
    some (HornSAT.solve (paint p.1.1 f))) compiled (const none) ((optionSome B).comp verdict)
  let data := ((TwoSAT.computableInPolyTime_chosenLiterals.prod id').comp directChecks_poly).prod id'
  refine ((tested.ite result (const none)).comp data).of_enc_eq ?_
  intro rows
  unfold fast withMask
  dsimp only [Function.comp_apply]
  apply congrArg (fun b : Option Bool => O b)
  split
  · cases compile rows <;> rfl
  · rfl

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold
