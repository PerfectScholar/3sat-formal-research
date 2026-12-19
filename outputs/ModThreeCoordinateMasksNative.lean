import ModThreeCoordinateMasksSolve
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.ModThreeDense.CoordinateMasks

open Signatures Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences (basis)

private abbrev E := encElem
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair E U
private abbrev Support := encList P
private abbrev Rep := encPair (encOption P) E

set_option maxHeartbeats 1500000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private def view : Rule ↪ ((Option (F × Nat)) × F) where
  toFun r := match r with
    | .constant rhs => (none,rhs)
    | .coordinate i c rhs => (some (c,i),rhs)
  inj' := by
    intro a b eq
    cases a <;> cases b <;> simp_all

private def RuleCode : Rule ↪ List Bool :=
  ⟨fun r => Rep (view r),fun _ _ eq => view.injective (Rep.injective eq)⟩
private abbrev Rules := encList RuleCode

private theorem view_poly : ComputableInPolyTime view RuleCode Rep :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

private theorem active_poly : ComputableInPolyTime (fun r : Row => active r.coeffs 0) encRow Support := by
  have nonzero : ComputableInPolyTime (fun p : F × Nat => p.1 != 0) P B :=
    bool_not.comp (beq (fst E U) (const 0))
  exact (filter nonzero).comp ((zipIdx E).comp rowCoeffs_poly)

private theorem describe_poly : ComputableInPolyTime describe encRow (encOption RuleCode) := by
  let length := (length_list P).comp active_poly
  let empty := beq length (const (encOut := U) 0)
  let single := beq length (const (encOut := U) 1)
  have constant := (optionSome Rep).comp ((const (encOut := encOption P) none).prod rowRhs_poly)
  have head := (headD (encA := P) (encL := Support) (0,0)).comp active_poly
  have unary := (optionSome Rep).comp (((optionSome P).comp head).prod rowRhs_poly)
  let calculate := empty.ite constant (single.ite unary (const (encOut := encOption Rep) none))
  refine calculate.of_enc_eq (fun r => ?_)
  change (encOption RuleCode) (describe r) = (encOption Rep)
    (if (active r.coeffs 0).length == 0 then some (none,r.rhs) else
      if (active r.coeffs 0).length == 1 then some (some ((active r.coeffs 0).headD (0,0)),r.rhs) else none)
  cases x : active r.coeffs 0 with
  | nil => simp [describe,x]; rfl
  | cons p rest =>
    rcases rest with _ | ⟨q,qs⟩
    · rcases p with ⟨c,i⟩
      simp [describe,x]; rfl
    · simp [describe,x]

private theorem constantOK_poly : ComputableInPolyTime constantOK RuleCode B := by
  let c := (snd (encOption P) E).comp view_poly
  let pick := (fst (encOption P) E).comp view_poly
  have neg : ComputableInPolyTime (fun x : F => -x) E E := .of_finite _
  let check := bool_not.comp (beq (neg.comp c) (const 2))
  let result := optionElimWithInput (body := fun (_ : Rule) (_ : F × Nat) => true)
    pick check (const true)
  exact result.of_enc_eq (fun r => by cases r <;> rfl)

private abbrev Point := encPair U E
private abbrev Test := encPair Point RuleCode

private theorem permits_poly : ComputableInPolyTime (fun p : (Nat × F) × Rule => permits p.1.1 p.1.2 p.2)
    Test B := by
  let word := view_poly.comp (snd Point RuleCode)
  let point := fst Test P
  let entry := snd Test P
  let same := beq point.fst'.fst' entry.snd'
  let b := (snd (encOption P) E).comp (word.comp point)
  let x := point.fst'.snd'
  let c := entry.fst'
  have action : ComputableInPolyTime (fun a : F × F × F => a.1*a.2.1-a.2.2 != 2)
      (encPair E (encPair E E)) B := .of_finite _
  let value := action.comp (c.prod (x.prod b))
  let get := (fst (encOption P) E).comp word
  have choose : ComputableInPolyTime
      (fun p : ((Nat × F) × Rule) × (F × Nat) =>
        if p.2.2 = p.1.1.1 then p.2.1*p.1.1.2-(view p.1.2).2 != 2 else true)
      (encPair Test P) B :=
    (same.ite value (const true)).of_enc_eq (fun p => by
      by_cases h : p.2.2 = p.1.1.1
      · simp [h]
      · have no : (p.1.1.1 == p.2.2) = false := by
          exact Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e).symm)
        simp [h,no])
  let result := optionElimWithInput
    (body := fun (p : (Nat × F) × Rule) (entry : F × Nat) =>
      if entry.2 = p.1.1 then entry.1*p.1.2-(view p.2).2 != 2 else true)
    get (const true) choose
  exact result.of_enc_eq (fun p => by rcases p with ⟨⟨i,x⟩,r⟩; cases r <;> rfl)

private abbrev Slot := encPair Rules U

private theorem allowed_poly : ComputableInPolyTime (fun p : List Rule × Nat => allowed p.1 p.2)
    Slot encWord := by
  let ctx := fst Slot E
  let ph := snd Slot E
  let rule := snd (encPair Slot E) RuleCode
  let pt := fst (encPair Slot E) RuleCode
  have tests : ComputableInPolyTime
      (fun p : ((List Rule × Nat) × F) × Rule => permits p.1.1.2 p.1.2 p.2) (encPair (encPair Slot E) RuleCode) B :=
    permits_poly.comp (((ctx.snd'.comp pt).prod (ph.comp pt)).prod rule)
  have test : ComputableInPolyTime
      (fun p : (List Rule × Nat) × F => p.1.1.all (permits p.1.2 p.2)) (encPair Slot E) B :=
    allWithInput (test := fun (p : (List Rule × Nat) × F) (r : Rule) => permits p.1.2 p.2 r) ctx.fst' tests
  exact filterWithInput (const phases) test

private abbrev Board := encPair U Rules

private theorem independent_poly : ComputableInPolyTime (fun p : Nat × List Rule => independent p.1 p.2)
    Board B := by
  let ctx := fst Board U
  let pos := snd Board U
  have allConst : ComputableInPolyTime (fun p : Nat × List Rule => p.2.all constantOK) Board B :=
    allWithInput (test := fun _ r => constantOK r) (snd U Rules) (constantOK_poly.comp (snd Board RuleCode))
  let slot := allowed_poly.comp (ctx.snd'.prod pos)
  have ok : ComputableInPolyTime (fun p : (Nat × List Rule) × Nat => !(allowed p.1.2 p.2).isEmpty)
      (encPair Board U) B :=
    bool_not.comp ((listIsEmpty (encA := E) (encL := encWord)).comp slot)
  have allSlots : ComputableInPolyTime
      (fun p : Nat × List Rule => (List.range p.1).all (fun i => !(allowed p.2 i).isEmpty)) Board B :=
    allWithInput (test := fun (p : Nat × List Rule) i => !(allowed p.2 i).isEmpty) (unary_range' (fst U Rules)) ok
  exact bool_and' allConst allSlots

theorem run_poly : ComputableInPolyTime (fun p : Nat × System => run p.1 p.2) (encPair U encSystem) O := by
  let I := encPair U encSystem
  have listed : ComputableInPolyTime (fun p : Nat × System => p.2.filterMap describe) I Rules :=
    CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
      (model := fun (_ : Nat × System) r => describe r) (snd U encSystem) (describe_poly.comp (snd I encRow))
  let flag := optionElimWithInput (body := fun (_ : Row) (_ : Rule) => true)
    describe_poly (const (encOut := B) false) (const true)
  have fits : ComputableInPolyTime (fun r => (describe r).isSome) encRow B :=
    flag.of_enc_eq (fun r => by cases describe r <;> simp)
  have allFit : ComputableInPolyTime (fun p : Nat × System => p.2.all (fun r => (describe r).isSome)) I B :=
    allWithInput (test := fun _ r => (describe r).isSome) (snd U encSystem) (fits.comp (snd I encRow))
  exact allFit.ite ((optionSome B).comp (independent_poly.comp ((fst U encSystem).prod listed))) (const none)

private theorem basis_poly : ComputableInPolyTime (fun p : Nat × Nat => basis p.1 p.2)
    (encPair U U) encRow := by
  let ctx := fst (encPair U U) U
  let i := snd (encPair U U) U
  let seen := beq i ctx.snd'
  have eval : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => if p.2 = p.1.2 then (1 : F) else 0)
      (encPair (encPair U U) U) E :=
    (seen.ite (const (encOut := E) 1) (const 0)).of_enc_eq (fun p => by simp [beq_iff_eq])
  have coeffs : ComputableInPolyTime (fun p : Nat × Nat => (List.range p.1).map (fun j => if j = p.2 then 1 else 0))
      (encPair U U) encWord :=
    mapWithInput (f := fun p j => if j = p.2 then 1 else 0) (unary_range' (fst U U)) eval
  exact rowMk_poly.comp (coeffs.prod (const 0))

private theorem coordinates_poly :
    ComputableInPolyTime (fun p : Nat × Trace => coordinates p.1 p.2) (encPair U encTrace) encSystem := by
  let I := encPair U encTrace
  let pre := fst I U
  let i := snd I U
  exact mapWithInput (unary_range' (fst U encTrace))
    (signature_poly.comp (pre.snd'.prod (basis_poly.comp (pre.fst'.prod i))))

theorem solve_poly : ComputableInPolyTime solve encInput O := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput encSystem := by fun_prop
  let head := fst encInput encTrace
  let y := snd encInput encTrace
  let forms := coordinates_poly.comp ((width.comp head).prod y)
  let run := run_poly.comp ((width.comp head).prod forms)
  let inner := optionElimWithInput (body := fun (q : Input) (ps : Trace) => CoordinateMasks.run q.width (coordinates q.width ps))
    prepare_poly (const (some false)) run
  let atom := snd encInput encRow
  have widthTest : ComputableInPolyTime (fun p : Input × Row => p.2.coeffs.length == p.1.width)
      (encPair encInput encRow) B :=
    beq ((length_list E).comp (rowCoeffs_poly.comp atom)) (width.comp (fst encInput encRow))
  have checked : ComputableInPolyTime checks encInput B :=
    allWithInput (test := fun (q : Input) (row : Row) => row.coeffs.length == q.width) rows widthTest
  exact checked.ite inner (const none)


/-- Nonzero coordinates and their positions are read directly from the dense row. -/
theorem activeSupport_poly :
    ComputableInPolyTime (fun r : Row => active r.coeffs 0) encRow (encList (encPair encElem encUnary)) :=
  active_poly

/-- Compute the normalized coordinate table from an already prepared trace. -/
theorem coordinateTable_poly :
    ComputableInPolyTime (fun p : Nat × Trace => coordinates p.1 p.2)
      (encPair encUnary encTrace) encSystem :=
  coordinates_poly


end CanonicalResidual.ModThreeDense.CoordinateMasks

