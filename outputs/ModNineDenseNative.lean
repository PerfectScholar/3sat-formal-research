import ModNineDense
import ModThreeDenseNative

namespace CanonicalResidual.ModNineDense

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

def encElem : E ↪ List Bool :=
  ⟨fun x => [x == 0,x == 1,x == 2,x == 3,x == 4,x == 5,x == 6,x == 7],by
    change ∀ a b : E,
      [a == 0,a == 1,a == 2,a == 3,a == 4,a == 5,a == 6,a == 7] =
      [b == 0,b == 1,b == 2,b == 3,b == 4,b == 5,b == 6,b == 7] → a = b
    decide +kernel⟩

abbrev encWord := encList encElem
enc_structure encRow : Row where front : encWord, back : encWord, rhs : encElem
abbrev encSystem := encList encRow
enc_structure encState : State where parked : encUnary, rows : encSystem
enc_structure encInput : Input where width : encUnary, rows : encSystem

private abbrev X := encElem
private abbrev W := encWord
private abbrev R := encRow
private abbrev S := encSystem
private abbrev Q := encState
private abbrev U := encUnary
private abbrev XX := encPair X X

private theorem elem_length (x : E) : (X x).length = 8 := rfl

private theorem word_length (word : List E) : (W word).length = 17 * word.length := by
  simp [W,encWord,length_encList,elem_length,Nat.mul_comm]

private theorem row_size {r e : Row}
    (bound : r.front.length + r.back.length ≤ e.front.length + e.back.length) :
    (R r).length ≤ (R e).length := by
  simp only [R,encRow_apply,encRowFields,encPair_apply,List.length_append,length_frame,word_length,elem_length]
  omega

private theorem map_size (rows : List Row) (run : Row → Row)
    (fits : ∀ r,(run r).front.length + (run r).back.length ≤ r.front.length + r.back.length) :
    (S (rows.map run)).length ≤ (S rows).length := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    have le : (encRow (run r)).length ≤ (encRow r).length := row_size (fits r)
    simp only [S,encSystem,List.map_cons,encList_cons,List.length_append,length_frame] at ih ⊢
    omega

theorem step_size (s : State) : (Q (step s)).length ≤ (Q s).length + 2 := by
  cases select : pivot s with
  | none =>
    have le := map_size s.rows postpone (fun r => by simp [postpone,List.length_tail,List.length_take]; omega)
    change (encSystem (s.rows.map postpone)).length ≤ (encSystem s.rows).length at le
    simp only [step,select,Q,encState_apply,encStateFields,encPair_apply,List.length_append,
      length_frame,encUnary_apply,List.length_replicate]
    omega
  | some p =>
    have le := map_size s.rows (clear p) (fun r => by
      simp only [clear,blend,List.length_map,List.length_zip,List.length_tail]
      have first := Nat.min_le_left (r.front.length-1) (p.front.length-1)
      have second := Nat.min_le_left r.back.length p.back.length
      omega)
    change (encSystem (s.rows.map (clear p))).length ≤ (encSystem s.rows).length at le
    simp only [step,select,Q,encState_apply,encStateFields,encPair_apply,List.length_append,
      length_frame,encUnary_apply,List.length_replicate]
    omega

theorem rowMk_poly : ComputableInPolyTime
    (fun p : List E × (List E × E) => (⟨p.1,p.2.1,p.2.2⟩ : Row)) (encPair W (encPair W X)) R := by
  fun_prop

theorem inputMk_poly : ComputableInPolyTime
    (fun p : Nat × List Row => (⟨p.1,p.2⟩ : Input)) (encPair U S) encInput := by
  fun_prop

private theorem stateMk_poly : ComputableInPolyTime
    (fun p : Nat × List Row => (⟨p.1,p.2⟩ : State)) (encPair U S) Q := by
  fun_prop

private theorem front_poly : ComputableInPolyTime Row.front R W := by fun_prop
private theorem back_poly : ComputableInPolyTime Row.back R W := by fun_prop
private theorem rhs_poly : ComputableInPolyTime Row.rhs R X := by fun_prop
private theorem rows_poly : ComputableInPolyTime State.rows Q S := by fun_prop
private theorem parked_poly : ComputableInPolyTime State.parked Q U := by fun_prop

private theorem lead_poly : ComputableInPolyTime lead R X :=
  (headD (encA := X) 0).comp front_poly

private theorem unit_poly : ComputableInPolyTime unit X encBool := ComputableInPolyTime.of_finite _

private theorem mix_poly :
    ComputableInPolyTime (fun p : (E × E) × (E × E) => mix p.1.1 p.1.2 p.2) (encPair XX XX) X :=
  ComputableInPolyTime.of_finite _

private theorem blend_poly : ComputableInPolyTime
    (fun p : (E × E) × (List E × List E) => blend p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair XX (encPair W W)) W := by
  let input := encPair XX (encPair W W)
  let words := (zip X X).comp (snd XX (encPair W W))
  let consts := (fst input XX).fst'
  exact mapWithInput (f := fun (p : (E × E) × (List E × List E)) q => mix p.1.1 p.1.2 q)
    words (mix_poly.comp (consts.prod (snd input XX)))

private theorem clear_poly : ComputableInPolyTime (fun p : Row × Row => clear p.1 p.2) (encPair R R) R := by
  let p := fst R R
  let r := snd R R
  let scales := (lead_poly.comp p).prod (lead_poly.comp r)
  let tail := (ComputableInPolyTime.tail (encA := X)).comp front_poly
  let f := blend_poly.comp (scales.prod ((tail.comp r).prod (tail.comp p)))
  let b := blend_poly.comp (scales.prod ((back_poly.comp r).prod (back_poly.comp p)))
  let rhs := mix_poly.comp (scales.prod ((rhs_poly.comp r).prod (rhs_poly.comp p)))
  exact rowMk_poly.comp (f.prod (b.prod rhs))

private theorem postpone_poly : ComputableInPolyTime postpone R R := by
  let firstEntry := (takeUnary X).comp (front_poly.prod (const (encOut := U) 1))
  exact rowMk_poly.comp (((ComputableInPolyTime.tail (encA := X)).comp front_poly).prod
    ((listAppend' firstEntry back_poly).prod rhs_poly))

theorem step_poly : ComputableInPolyTime step Q Q := by
  let test := unit_poly.comp (lead_poly.comp (snd Q R))
  let found := findWithInput (test := fun (_ : State) r => unit (lead r)) rows_poly test
  let later := stateMk_poly.comp (((unary_add' parked_poly (const 1))).prod ((map postpone_poly).comp rows_poly))
  let source := fst Q R
  let applyPivot := mapWithInput (f := fun (p : State × Row) e => clear p.2 e)
    (rows_poly.comp source) (clear_poly.comp ((fst (encPair Q R) R).snd'.prod (snd (encPair Q R) R)))
  let changed := stateMk_poly.comp ((parked_poly.comp source).prod applyPivot)
  refine (optionElimWithInput (body := fun (s : State) r => ⟨s.parked,s.rows.map (clear r)⟩)
    found later changed).of_enc_eq ?_
  intro s
  simp only [step,pivot,Function.comp_def]
  cases s.rows.find? (fun r => unit (lead r)) <;> rfl

private theorem digit_poly : ComputableInPolyTime digit X ModThreeDense.encElem :=
  ComputableInPolyTime.of_finite _

theorem divide_poly : ComputableInPolyTime divide Q ModThreeDense.encInput := by
  let f := (map digit_poly).comp back_poly
  let b := digit_poly.comp rhs_poly
  let row := ModThreeDense.rowMk_poly.comp (f.prod b)
  exact ModThreeDense.inputMk_poly.comp (parked_poly.prod ((map row).comp rows_poly))

theorem finish_poly : ComputableInPolyTime finish Q encBool := by
  let tested := bool_not.comp (unit_poly.comp (rhs_poly.comp (snd Q R)))
  let rhs := allWith tested id' rows_poly
  exact bool_and' rhs (ModThreeDense.decide_poly.comp divide_poly)

theorem decide_poly : ComputableInPolyTime decide encInput encBool := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  have first : ComputableInPolyTime start encInput Q := stateMk_poly.comp ((const (encOut := U) 0).prod rows)
  have eliminate : ComputableInPolyTime (fun q : Input => step^[q.width] (start q)) encInput Q :=
    .iterate_of_bounded_growth width first step_poly (growth := 2) step_size
  exact finish_poly.comp eliminate

namespace Projection

private abbrev B := encBool
private abbrev Marks := encList B
private abbrev TraceState := encPair Marks Q
private abbrev D := ModThreeDense.encElem
private abbrev DW := ModThreeDense.encWord
private abbrev DR := ModThreeDense.encRow
private abbrev DI := ModThreeDense.encInput
private abbrev DS := ModThreeDense.encSystem

private theorem record_poly : ComputableInPolyTime record TraceState TraceState := by
  let s := snd Marks Q
  let test := unit_poly.comp (lead_poly.comp (snd TraceState R))
  let found := findWithInput (test := fun (_ : List Bool × State) r => unit (lead r))
    (rows_poly.comp s) test
  let later := stateMk_poly.comp ((unary_add' (parked_poly.comp s) (const 1)).prod
    ((map postpone_poly).comp (rows_poly.comp s)))
  let carry := fst TraceState R
  let q := carry.snd'
  let done := mapWithInput (f := fun (p : (List Bool × State) × Row) e => clear p.2 e)
    (rows_poly.comp q) (clear_poly.comp ((fst (encPair TraceState R) R).snd'.prod (snd (encPair TraceState R) R)))
  let changed := stateMk_poly.comp ((parked_poly.comp q).prod done)
  exact (optionElimWithInput (body := fun (p : List Bool × State) r =>
    (false :: p.1,⟨p.2.parked,p.2.rows.map (clear r)⟩)) found
    ((cons' (const true) (fst Marks Q)).prod later)
    ((cons' (const false) carry.fst').prod changed)).of_enc_eq (fun p => by
      simp only [record,pivot,Function.comp_def]
      cases p.2.rows.find? (fun r => unit (lead r)) <;> rfl)

theorem record_size (s : List Bool × State) : (TraceState (record s)).length ≤ (TraceState s).length + 8 := by
  have rest := step_size s.2
  have bit : (B (keepHead s.2)).length = 1 := rfl
  simp only [record_eq,TraceState,length_encPair,Marks,encList_cons,List.length_append,length_frame,bit]
  omega

theorem collect_poly : ComputableInPolyTime collect encInput TraceState := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  let first := (const (encOut := Marks) []).prod
    (stateMk_poly.comp ((const (encOut := U) 0).prod rows))
  exact .iterate_of_bounded_growth width first record_poly (growth := 8) record_size

private def write (s : List F × List F) (flag : Bool) : List F × List F :=
  if flag then (s.2.headD 0 :: s.1,s.2.tail) else (0 :: s.1,s.2)

private theorem write_exact (path : List Bool) (s : List F × List F) :
    (path.foldl write s).1 = (inflate path s.2).reverse ++ s.1 := by
  induction path generalizing s with
  | nil => simp [inflate]
  | cons flag tail ih =>
    rw [List.foldl_cons,ih]
    cases flag <;> simp [write,inflate,List.reverse_cons,List.append_assoc]

private abbrev Out := encPair DW DW

private theorem write_poly : ComputableInPolyTime (fun p : (List F × List F) × Bool => write p.1 p.2)
    (encPair Out B) Out := by
  let s := fst Out B
  let flag := snd Out B
  let next := (headD (encA := D) 0).comp s.snd'
  let after := (ComputableInPolyTime.tail (encA := D)).comp s.snd'
  exact flag.ite' ((cons' next s.fst').prod after) ((cons' (const (encOut := D) 0) s.fst').prod s.snd')

private theorem write_size (s : List F × List F) (flag : Bool) :
    (Out (write s flag)).length ≤ (Out s).length + 10 := by
  have grow (x : F) : (D x).length = 2 := rfl
  have shrink : (encList ModThreeDense.encElem s.2.tail).length ≤
      (encList ModThreeDense.encElem s.2).length := by
    simp [length_encList,grow]
  cases flag <;>
    simp only [write,Bool.false_eq_true,ite_false,ite_true,Out,length_encPair,DW,
      ModThreeDense.encWord,encList_cons,List.length_append,length_frame,grow] <;> omega

theorem inflate_poly : ComputableInPolyTime (fun p : List Bool × List F => inflate p.1 p.2)
    (encPair Marks DW) DW := by
  have loop := foldl_of_bounded_growth (growth := 10) (fst Marks DW)
    ((const (encOut := DW) []).prod (snd Marks DW)) write_poly write_size
  refine ((listReverse D).comp ((fst DW DW).comp loop)).of_enc_eq ?_
  rintro ⟨p,a⟩
  simp only [Function.comp_apply,write_exact,List.append_nil,List.reverse_reverse]

theorem initial_poly : ComputableInPolyTime initial encInput DI := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  let castDown : ComputableInPolyTime residue X D := ComputableInPolyTime.of_finite _
  let left := (map castDown).comp front_poly
  let right := castDown.comp rhs_poly
  let row := ModThreeDense.rowMk_poly.comp (left.prod right)
  exact ModThreeDense.inputMk_poly.comp (width.prod ((map row).comp rows))

theorem scatter_poly :
    ComputableInPolyTime (fun p : List Bool × ModThreeDense.Row => scatter p.1 p.2) (encPair Marks DR) DR := by
  let row := snd Marks DR
  let coeff := (listReverse D).comp (ModThreeDense.rowCoeffs_poly.comp row)
  let out := inflate_poly.comp ((fst Marks DR).prod coeff)
  exact ModThreeDense.rowMk_poly.comp (out.prod (ModThreeDense.rowRhs_poly.comp row))

theorem checkedOutput_poly : ComputableInPolyTime
    (fun p : Input × (List Bool × State) => checkedOutput p.1 p.2) (encPair encInput TraceState) (encOption DI) := by
  let input := encPair encInput TraceState
  let q := fst encInput TraceState
  let state := snd encInput TraceState
  let rows := rows_poly.comp state.snd'
  let test := bool_not.comp (unit_poly.comp (rhs_poly.comp (snd input R)))
  let rhs := allWith test id' rows
  have width : ComputableInPolyTime ModThreeDense.Input.width DI U :=
    ModThreeDense.encInput_width_polyTime (id' (encIn := DI))
  have tab : ComputableInPolyTime ModThreeDense.Input.rows DI DS :=
    ModThreeDense.encInput_rows_polyTime (id' (encIn := DI))
  let init := initial_poly.comp q
  let reduced := tab.comp (divide_poly.comp state.snd')
  let ctx := fst input DR
  let flags := (listReverse B).comp ctx.snd'.fst'
  let each := scatter_poly.comp (flags.prod (snd input DR))
  let enlarged := mapWithInput (f := fun (p : Input × (List Bool × State)) r => scatter p.2.1.reverse r) reduced each
  let outcome := ModThreeDense.inputMk_poly.comp ((width.comp init).prod (listAppend' (tab.comp init) enlarged))
  exact rhs.ite' ((optionSome DI).comp outcome) (const (encOut := encOption DI) none)

theorem project_poly : ComputableInPolyTime project encInput (encOption DI) :=
  checkedOutput_poly.comp ((id' (encIn := encInput)).prod collect_poly)

end Projection

end CanonicalResidual.ModNineDense
