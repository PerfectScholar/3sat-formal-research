import ModFourDense
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

namespace CanonicalResidual.ModFourDense

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

def encElem : E ↪ List Bool :=
  ⟨fun x => [x == 0,x == 1,x == 2],by
    change ∀ a b : E,[a == 0,a == 1,a == 2]=[b == 0,b == 1,b == 2]→a=b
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

private theorem elem_length (x : E) : (X x).length = 3 := rfl

private theorem word_length (word : List E) : (W word).length = 7 * word.length := by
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

private theorem digit_poly : ComputableInPolyTime digit X encBool :=
  ComputableInPolyTime.of_finite _

theorem divide_poly : ComputableInPolyTime divide Q XORSAT.Dense.encInput := by
  let f := listToBits.comp ((map digit_poly).comp back_poly)
  let b := digit_poly.comp rhs_poly
  let row : ComputableInPolyTime (fun r : Row => (⟨r.back.map digit,digit r.rhs⟩ : XORSAT.Dense.Row))
      R XORSAT.Dense.encRow := XORSAT.Dense.encRow_mk_polyTime f b
  exact XORSAT.Dense.encInput_mk_polyTime parked_poly ((map row).comp rows_poly)

theorem finish_poly : ComputableInPolyTime finish Q encBool := by
  let tested := bool_not.comp (unit_poly.comp (rhs_poly.comp (snd Q R)))
  let rhs := allWith tested id' rows_poly
  exact bool_and' rhs (XORSAT.Dense.computableInPolyTime_decide.comp divide_poly)

theorem decide_poly : ComputableInPolyTime decide encInput encBool := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  have first : ComputableInPolyTime start encInput Q := stateMk_poly.comp ((const (encOut := U) 0).prod rows)
  have eliminate : ComputableInPolyTime (fun q : Input => step^[q.width] (start q)) encInput Q :=
    .iterate_of_bounded_growth width first step_poly (growth := 2) step_size
  exact finish_poly.comp eliminate


#print axioms step_poly
#print axioms step_size
#print axioms finish_poly
#print axioms decide_poly

end CanonicalResidual.ModFourDense

