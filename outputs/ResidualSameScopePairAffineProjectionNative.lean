import ResidualSameScopePairAffineProjectionSolve
import ResidualSameScopePairBoundaryNative
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)
open PhaseJoin.AffineWidthTwo (negate_poly)

set_option maxRecDepth 11500
set_option maxHeartbeats 4900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList B
private abbrev T := encPair V (encList W)
private abbrev TS := encList T
private abbrev P := encPair N N
private abbrev Ps := encPair P P
private abbrev X := encPair N P
private abbrev F := encPair N Ps
private abbrev H := encPair B B
private abbrev M := encPair H H
private abbrev J := encPair T X
private abbrev S := encPair encSystem encSystem
private abbrev D := encPair Ps (encPair M M)
private abbrev U := encPair F (encPair T T)
private abbrev I := encPair U encSystem
private abbrev C := encCNF
private abbrev R := encList (encPair N B)
private abbrev Raw := encPair (encPair F C) encSystem
private abbrev Out := encOption B

theorem seen_poly (s a b : Bool) :
    ComputableInPolyTime (fun q : Table × (Nat × Port) => seen q.1 q.2.1 q.2.2 s a b) J B := by
  let q := fst J W
  let ptr := q.snd'
  let localWord := q.fst'.fst'.prod (snd J W)
  let checkS := beq (value_poly.comp (localWord.prod ptr.fst')) (const s)
  let checkA := beq (value_poly.comp (localWord.prod ptr.snd'.fst')) (const a)
  let checkB := beq (value_poly.comp (localWord.prod ptr.snd'.snd')) (const b)
  exact anyWithInput (test := fun (q : Table × (Nat × Port)) w =>
    (value q.1.1 w q.2.1 == s) && (value q.1.1 w q.2.2.1 == a) && (value q.1.1 w q.2.2.2 == b))
    (fst T X).snd' (bool_and' (bool_and' checkS checkA) checkB)

theorem mask_poly : ComputableInPolyTime (fun q : Table × (Nat × Port) => mask q.1 q.2.1 q.2.2) J M :=
  ((seen_poly false false false).prod (seen_poly false true true)).prod
    ((seen_poly false false true).prod (seen_poly false true false))

theorem symmetric_poly :
    ComputableInPolyTime (fun q : Table × (Nat × Port) => symmetric q.1 q.2.1 q.2.2) J B := by
  let s0 := beq (seen_poly true false false) (seen_poly false true true)
  let s1 := beq (seen_poly true false true) (seen_poly false true false)
  let s2 := beq (seen_poly true true false) (seen_poly false false true)
  let s3 := beq (seen_poly true true true) (seen_poly false false false)
  exact bool_and' (bool_and' (bool_and' s0 s1) s2) s3

private theorem make_poly :
    ComputableInPolyTime (fun p : Names × Bool => AffineEquation.mk p.1 p.2) (encPair V B) encEqn := by
  fun_prop

private theorem vars_poly : ComputableInPolyTime (fun p : Port => [p.1,p.2]) P V :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem unary_poly :
    ComputableInPolyTime (fun p : Port × Flags => unary p.1 p.2) (encPair P H) encEqn := by
  let bits := snd P H
  let same := beq bits.fst' bits.snd'
  let merged := make_poly.comp ((const []).prod (bool_not.comp bits.fst'))
  let splitRow := make_poly.comp ((vars_poly.comp (fst P H)).prod bits.snd')
  exact same.ite merged splitRow

private theorem support_poly :
    ComputableInPolyTime (fun p : Port × Bool => support p.1 p.2) (encPair P B) V :=
  (snd P B).ite (vars_poly.comp (fst P B)) (const [])

private theorem selected0_poly :
    ComputableInPolyTime (fun m : Mask => selected m false) M B := (fst H H).snd'

private theorem slope_poly : ComputableInPolyTime slope M B :=
  bool_xor.comp (selected0_poly.prod (snd H H).snd')

private theorem domains_poly :
    ComputableInPolyTime (fun m : Mask => (domain m false,domain m true)) M H :=
  (bool_or.comp (fst H H)).prod (bool_or.comp (snd H H))

private theorem singles_poly :
    ComputableInPolyTime (fun m : Mask => (single m false,single m true)) M H :=
  (bool_xor.comp (fst H H)).prod (bool_xor.comp (snd H H))

theorem wrong_poly :
    ComputableInPolyTime (fun p : Ports × (Mask × Mask) => wrong p.1 p.2.1 p.2.2) D encEqn := by
  let ports := fst Ps (encPair M M)
  let l := (snd Ps (encPair M M)).fst'
  let r := (snd Ps (encPair M M)).snd'
  let base := vars_poly.comp (ports.fst'.fst'.prod ports.snd'.fst')
  let sideL := support_poly.comp (ports.fst'.prod (slope_poly.comp l))
  let sideR := support_poly.comp (ports.snd'.prod (slope_poly.comp r))
  let rhs := bool_not.comp (bool_xor.comp ((selected0_poly.comp l).prod (selected0_poly.comp r)))
  exact make_poly.comp ((listAppend' base (listAppend' sideL sideR)).prod rhs)

theorem compile_poly :
    ComputableInPolyTime (fun p : Ports × (Mask × Mask) => compile p.1 p.2.1 p.2.2) D S := by
  let ports := fst Ps (encPair M M)
  let l := (snd Ps (encPair M M)).fst'
  let r := (snd Ps (encPair M M)).snd'
  let dl := unary_poly.comp (ports.fst'.prod (domains_poly.comp l))
  let dr := unary_poly.comp (ports.snd'.prod (domains_poly.comp r))
  let sl := unary_poly.comp (ports.fst'.prod (singles_poly.comp l))
  let sr := unary_poly.comp (ports.snd'.prod (singles_poly.comp r))
  exact (cons' dl (cons' dr (const []))).prod (cons' sl (cons' sr (cons' wrong_poly (const []))))

private theorem triple_poly :
    ComputableInPolyTime (fun p : Nat × Port => [p.1,p.2.1,p.2.2]) X V :=
  cons' (fst N P) (vars_poly.comp (snd N P))

theorem extract_poly : ComputableInPolyTime extract U (encOption S) := by
  let fr := fst F (encPair T T)
  let tbl := snd F (encPair T T)
  let left := fr.fst'.prod fr.snd'.fst'
  let right := fr.fst'.prod fr.snd'.snd'
  let leftInput := tbl.fst'.prod left
  let rightInput := tbl.snd'.prod right
  let seenOut := contains (listAppend' (vars_poly.comp fr.snd'.fst') (vars_poly.comp fr.snd'.snd')) fr.fst'
  let exactL := beq tbl.fst'.fst' (triple_poly.comp left)
  let exactR := beq tbl.snd'.fst' (triple_poly.comp right)
  let checked := bool_and' (bool_and' (bool_and' exactL exactR)
    (symmetric_poly.comp leftInput)) (symmetric_poly.comp rightInput)
  let summaries := (mask_poly.comp leftInput).prod (mask_poly.comp rightInput)
  let target := (optionSome S).comp (compile_poly.comp (fr.snd'.prod summaries))
  exact seenOut.ite (const none) (checked.ite target (const none))

theorem solveSummary_poly :
    ComputableInPolyTime (fun q : Equations × Summary => solveSummary q.1 q.2)
      (encPair encSystem S) B := by
  let G := encPair encSystem S
  let input := fst G encEqn
  let all := listAppend' input.fst' input.snd'.fst'
  let attempt := XORSAT.computableInPolyTime_solve.comp
    (cons' (negate_poly.comp (snd G encEqn)) all)
  exact anyWithInput (test := fun (q : Equations × Summary) e =>
    XORSAT.solve (PhaseJoin.AffineWidthTwo.negate e :: (q.1 ++ q.2.1)))
    (snd encSystem S).snd' attempt

theorem run_poly : ComputableInPolyTime run I Out := by
  let block := fst U encSystem
  let f := snd U encSystem
  let used := contains (PhaseJoin.AffineRows.labels_poly.comp f) block.fst'.fst'
  let found := extract_poly.comp block
  let decideSummary := solveSummary_poly.comp ((fst I S).snd'.prod (snd I S))
  let out := optionMapWithInput (f := fun (q : Input) s => solveSummary q.2 s) found decideSummary
  exact used.ite (const none) out

attribute [local irreducible] tables run fromCNF in
theorem fromCNF_poly : ComputableInPolyTime fromCNF Raw Out := by
  let known := fst (encPair F C) encSystem
  let f := known.snd'
  let ctx := snd (encPair F C) encSystem
  let fits := allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
    (id' (encIn := C)) (unary_le' ((length_list (encPair N B)).comp (snd C R)) (const 3))
  let tv := tables_poly.comp f
  let len := (length_list T).comp tv
  let count := bool_and' (unary_le' len (const 2)) (unary_le' (const 2) len)
  let l := listGetDWithInput tv (const 0) (([],[]) : Table)
  let r := listGetDWithInput tv (const 1) (([],[]) : Table)
  let result := run_poly.comp ((known.fst'.prod (l.prod r)).prod ctx)
  apply ((fits.comp f).ite (count.ite result (const none)) (const none)).of_enc_eq
  intro q
  have same (ts : Tables) :
      (match ts with
        | [l,r] => run ((q.1.1,(l,r)),q.2)
        | _ => none) =
      (if decide (ts.length ≤ 2) && decide (2 ≤ ts.length) then
        run ((q.1.1,(ts.getD 0 ([],[]),ts.getD 1 ([],[]))),q.2)
      else none) := by
    cases ts with
    | nil => rfl
    | cons l tail =>
      cases tail with
      | nil => rfl
      | cons r tail =>
        cases tail with
        | nil => rfl
        | cons u us => simp
  change Out (fromCNF q) =
    Out (if NAE.SharedSelectors.widthCheck q.1.2 then
      if decide ((tables q.1.2).length ≤ 2) && decide (2 ≤ (tables q.1.2).length) then
        run ((q.1.1,((tables q.1.2).getD 0 ([],[]),(tables q.1.2).getD 1 ([],[]))),q.2)
      else none
    else none)
  by_cases checked : NAE.SharedSelectors.widthCheck q.1.2 = true
  · simp only [fromCNF,ite_eq_left checked]
    exact congrArg (fun v : Option Bool => Out v) (same (tables q.1.2))
  · simp only [fromCNF,ite_eq_right checked]

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

