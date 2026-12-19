import ModThreeMixedCoordinateMasks

namespace CanonicalResidual.ModThreeDense.MixedMasks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signatures (Trace encTrace prepare prepare_poly)

set_option maxHeartbeats 10500000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev L := encPair N B
private abbrev C := encList L
private abbrev CN := encList C
private abbrev RW := encRow
private abbrev S := encSystem
private abbrev O := encOption B
private abbrev Base := encPair U S
private abbrev FormInput := encPair U (encPair encTrace CN)
abbrev encProblem := encPair encInput CN

private theorem zero_poly : ComputableInPolyTime zero U RW := by
  let word := replicate (id' (encIn := U)) (const (encOut := E) (0 : F))
  exact encRow_mk_polyTime word (const 0)

private theorem add_poly : ComputableInPolyTime (fun p : Row × Row => add p.1 p.2) (encPair RW RW) RW := by
  have plus : ComputableInPolyTime (fun t : F × F => t.1+t.2) (encPair E E) E := .of_finite _
  let r := fst RW RW
  let s := snd RW RW
  let u := rowCoeffs_poly.comp r
  let v := rowCoeffs_poly.comp s
  let rhs := plus.comp ((rowRhs_poly.comp r).prod (rowRhs_poly.comp s))
  let word := (map plus).comp ((zip E E).comp (u.prod v))
  exact encRow_mk_polyTime word rhs

theorem not_poly : ComputableInPolyTime notRow RW RW := by
  have neg : ComputableInPolyTime (fun x : F => -x) E E := .of_finite _
  have c : ComputableInPolyTime (fun x : F => -1-x) E E := .of_finite _
  exact encRow_mk_polyTime ((map neg).comp rowCoeffs_poly) (c.comp rowRhs_poly)

private theorem minusOne_poly : ComputableInPolyTime minusOne RW RW := by
  have c : ComputableInPolyTime (fun x : F => x+1) E E := .of_finite _
  exact encRow_mk_polyTime rowCoeffs_poly (c.comp rowRhs_poly)

theorem literal_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Literal Nat => literal p.1.1 p.1.2 p.2)
      (encPair Base L) RW := by
  let input := fst Base L
  let l := snd Base L
  let rows := input.snd'
  let numeral := l.fst'
  let maxIndex := unary_to_binary.comp ((length_list RW).comp rows)
  let lookup := listGetD_binary (encA := RW) (zero 0) rows numeral
  let bounded := binary_lt' numeral maxIndex
  let chosen := bounded.ite lookup (zero_poly.comp input.fst')
  have exactRead :
      ComputableInPolyTime (fun p : (Nat × System) × Literal Nat => p.1.2.getD p.2.1 (zero p.1.1))
        (encPair Base L) RW := by
    apply chosen.of_enc_eq
    intro p
    by_cases h : p.2.1 < p.1.2.length
    · simp [Function.comp_def,h]
    · simp [Function.comp_def,h,List.getD_eq_getElem?_getD]
  exact l.snd'.ite exactRead (not_poly.comp exactRead)

theorem clause_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => clause p.1.1 p.1.2 p.2)
      (encPair Base C) RW := by
  let src := fst Base C
  let c := snd Base C
  let count := (length_list L).comp c
  let pickFirst := listGetDWithInput c (const 0) ((0,false) : Literal Nat)
  let pickSecond := listGetDWithInput c (const 1) ((0,false) : Literal Nat)
  let l := literal_poly.comp (src.prod pickFirst)
  let r := literal_poly.comp (src.prod pickSecond)
  let empty := minusOne_poly.comp (zero_poly.comp src.fst')
  let one := minusOne_poly.comp l
  let two := minusOne_poly.comp (add_poly.comp (l.prod r))
  apply ((beq count (const 1)).ite one ((beq count (const 2)).ite two empty)).of_enc_eq
  rintro ⟨p, _ | ⟨l,_ | ⟨r,_ | ⟨s,c⟩⟩⟩⟩ <;> rfl

theorem checkSide_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => checkSide p.1 p.2) (encPair U CN) B := by
  let e := encPair (encPair U CN) C
  let src := fst (encPair U CN) C
  let c := snd (encPair U CN) C
  let count := (length_list L).comp c
  let size := unary_le' count (const 2)
  let item := snd e L
  let dest := unary_to_binary.comp (fst e L).fst'.fst'
  have indexes : ComputableInPolyTime
      (fun p : (Nat × CNF Nat) × Clause Nat => p.2.all fun l => Decidable.decide (l.1 < p.1.1))
      e B :=
    allWithInput (test := fun (p : (Nat × CNF Nat) × Clause Nat) l => Decidable.decide (l.1 < p.1.1))
      c (binary_lt' item.fst' dest)
  exact allWithInput
    (test := fun (p : Nat × CNF Nat) c =>
      Decidable.decide (c.length ≤ 2) && c.all (fun l => Decidable.decide (l.1 < p.1)))
    (snd U CN) (bool_and' size indexes)

theorem forms_poly :
    ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => forms p.1 p.2.1 p.2.2)
      FormInput S := by
  let n := fst U (encPair encTrace CN)
  let ps := (snd U (encPair encTrace CN)).fst'
  let f := (snd U (encPair encTrace CN)).snd'
  let base := CoordinateMasks.coordinateTable_poly.comp (n.prod ps)
  let pair := encPair FormInput S
  let prep := fst pair C
  let clauseIn := ((fst FormInput S).fst').prod (snd FormInput S)
  let addSide := mapWithInput (f := fun (p : (Nat × Trace × CNF Nat) × System) c => clause p.1.1 p.2 c)
    (f.comp (fst FormInput S)) (clause_poly.comp ((clauseIn.comp prep).prod (snd pair C)))
  exact (listAppend' (snd FormInput S) addSide).comp ((id' (encIn := FormInput)).prod base)

private theorem checks_poly : ComputableInPolyTime checks encInput B := by
  let row := snd encInput RW
  let width := encInput_width_polyTime (fst encInput RW)
  have check := beq ((length_list E).comp (rowCoeffs_poly.comp row)) width
  exact allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width)
    (encInput_rows_polyTime (id' (encIn := encInput))) check

theorem solve_poly : ComputableInPolyTime solve encProblem O := by
  let sys := fst encInput CN
  let side := snd encInput CN
  let prepared := prepare_poly.comp sys
  let test := bool_and' (checks_poly.comp sys)
    (checkSide_poly.comp ((encInput_width_polyTime sys).prod side))
  let before := fst encProblem encTrace
  let n := encInput_width_polyTime (sys.comp before)
  let ps := snd encProblem encTrace
  let arguments := n.prod (ps.prod (side.comp before))
  let read := forms_poly.comp arguments
  have eval : ComputableInPolyTime
      (fun p : Problem × Trace => PairMasks.Contract.verdict p.1.1.width (forms p.1.1.width p.2 p.1.2))
      (encPair encProblem encTrace) O :=
    PairMasks.Contract.verdict_poly.comp (n.prod read)
  let normal := optionElimWithInput
    (body := fun (q : Problem) ps => PairMasks.Contract.verdict q.1.width (forms q.1.width ps q.2))
    prepared (const (some false)) eval
  exact test.ite normal (const none)

end CanonicalResidual.ModThreeDense.MixedMasks
