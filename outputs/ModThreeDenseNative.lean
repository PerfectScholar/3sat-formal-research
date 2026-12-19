import ModThreeDense

namespace CanonicalResidual.ModThreeDense

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

def encElem : F ↪ List Bool :=
  ⟨fun a => [a == 1,a == 2],by
    change ∀ a b : F, [a == 1,a == 2] = [b == 1,b == 2] → a = b
    decide +kernel⟩

abbrev encWord := encList encElem

enc_structure encRow : Row where coeffs : encWord, rhs : encElem
abbrev encSystem := encList encRow
enc_structure encInput : Input where width : encUnary, rows : encSystem

private abbrev E := encElem
private abbrev Pair := encPair E E

private theorem elem_length (a : F) : (encElem a).length = 2 := rfl

private theorem word_length (a : List F) : (encWord a).length = 5 * a.length := by
  simp [encWord,length_encList,elem_length,Nat.mul_comm]

private theorem row_length_mono {e r : Row} (h : e.coeffs.length ≤ r.coeffs.length) :
    (encRow e).length ≤ (encRow r).length := by
  simp only [encRow_apply,encRowFields,encPair_apply,List.length_append,length_frame,word_length,elem_length]
  omega

private theorem map_rows_le (g : Row → Row) (h : ∀ e,(g e).coeffs.length ≤ e.coeffs.length)
    (sys : System) : (encSystem (sys.map g)).length ≤ (encSystem sys).length := by
  induction sys with
  | nil => rfl
  | cons e tail ih =>
    have size := row_length_mono (h e)
    simp only [encSystem,List.map_cons,encList_cons,List.length_append,length_frame] at ih ⊢
    omega

theorem step_size (sys : System) : (encSystem (step sys)).length ≤ (encSystem sys).length := by
  unfold step
  split
  · apply map_rows_le
    intro e
    simp only [drop,List.length_tail]
    exact Nat.sub_le _ _
  · apply map_rows_le
    intro e
    simp only [clear,List.length_map,List.length_zip]
    exact (Nat.min_le_left _ _).trans (by rw [List.length_tail]; exact Nat.sub_le _ _)

private theorem combine_poly : ComputableInPolyTime
    (fun p : (F × F) × (F × F) => combine p.1.1 p.1.2 p.2) (encPair Pair Pair) E :=
  ComputableInPolyTime.of_finite _

private theorem rhs_poly : ComputableInPolyTime Row.rhs encRow E := by fun_prop
private theorem coeffs_poly : ComputableInPolyTime Row.coeffs encRow encWord := by fun_prop

theorem rowMk_poly :
    ComputableInPolyTime (fun p : List F × F => (⟨p.1,p.2⟩ : Row)) (encPair encWord E) encRow := by
  fun_prop

theorem inputMk_poly :
    ComputableInPolyTime (fun p : Nat × System => (⟨p.1,p.2⟩ : Input))
      (encPair encUnary encSystem) encInput := by
  fun_prop

private theorem tail_poly : ComputableInPolyTime (fun e : Row => e.coeffs.tail) encRow encWord :=
  (ComputableInPolyTime.tail (encA := E)).comp coeffs_poly

private theorem lead_poly : ComputableInPolyTime lead encRow E :=
  (headD (encA := E) 0).comp coeffs_poly

private theorem drop_poly : ComputableInPolyTime drop encRow encRow :=
  rowMk_poly.comp (tail_poly.prod rhs_poly)

private theorem clear_poly :
    ComputableInPolyTime (fun p : Row × Row => clear p.1 p.2) (encPair encRow encRow) encRow := by
  let input := encPair encRow encRow
  let p := fst encRow encRow
  let e := snd encRow encRow
  let pair := (lead_poly.comp p).prod (lead_poly.comp e)
  let zipped := (zip E E).comp ((tail_poly.comp e).prod (tail_poly.comp p))
  let base := fst input Pair
  let item := snd input Pair
  let transform := combine_poly.comp ((pair.comp base).prod item)
  let coefficients := mapWithInput (f := fun (p : Row × Row) term => combine (lead p.1) (lead p.2) term)
    zipped transform
  let rhs := combine_poly.comp (pair.prod ((rhs_poly.comp e).prod (rhs_poly.comp p)))
  exact rowMk_poly.comp (coefficients.prod rhs)

theorem step_poly : ComputableInPolyTime step encSystem encSystem := by
  let scan := fst encSystem encRow
  let row := snd encSystem encRow
  let test := bool_not.comp (beq (lead_poly.comp row) (const 0))
  let found := findWithInput (test := fun (_ : System) e => lead e != 0) (id' (encIn := encSystem)) test
  let carried := encPair encSystem encRow
  let current := fst carried encRow
  let each := clear_poly.comp (current.snd'.prod (snd carried encRow))
  let applyPivot := mapWithInput (f := fun (x : System × Row) e => clear x.2 e)
    (fst encSystem encRow) each
  exact (optionElimWithInput (body := fun (sys : System) p => sys.map (clear p))
    found (map drop_poly) applyPivot).of_enc_eq (fun sys => by
      unfold step
      cases sys.find? (fun e => lead e != 0) <;> rfl)

theorem decide_poly : ComputableInPolyTime decide encInput encBool := by
  have loop : ComputableInPolyTime (fun q : Input => step^[q.width] q.rows) encInput encSystem :=
    .iterate_of_bounded_growth (by fun_prop) (by fun_prop)
      step_poly (growth := 0) (fun sys => by simpa using step_size sys)
  have sizes : ComputableInPolyTime checks encInput encBool := by
    unfold checks
    fun_prop
  have done : ComputableInPolyTime (fun sys : System => sys.all (fun e => e.rhs == 0)) encSystem encBool :=
    allWithInput (test := fun (_ : System) e => e.rhs == 0) (id' (encIn := encSystem))
      (beq (rhs_poly.comp (snd encSystem encRow)) (const 0))
  exact sizes.bool_and' (done.comp loop)

theorem rowCoeffs_poly : ComputableInPolyTime Row.coeffs encRow encWord := coeffs_poly
theorem rowRhs_poly : ComputableInPolyTime Row.rhs encRow encElem := rhs_poly
theorem rowLead_poly : ComputableInPolyTime lead encRow encElem := lead_poly
theorem rowDrop_poly : ComputableInPolyTime drop encRow encRow := drop_poly

theorem row_size_mono {e r : Row} (h : e.coeffs.length ≤ r.coeffs.length) :
    (encRow e).length ≤ (encRow r).length := row_length_mono h

theorem pivotOf_poly : ComputableInPolyTime pivotOf encSystem (encOption encRow) :=
  findWithInput (test := fun (_ : System) e => lead e != 0) (id' (encIn := encSystem))
    (bool_not.comp (beq (lead_poly.comp (snd encSystem encRow)) (const 0)))

theorem eliminate_poly : ComputableInPolyTime
    (fun s : System × Option Row => s.2.elim (s.1.map drop) fun p => s.1.map (clear p))
    (encPair encSystem (encOption encRow)) encSystem := by
  let input := encPair encSystem (encOption encRow)
  let outer := fst input encRow
  let block := encPair input encRow
  let each := clear_poly.comp ((fst block encRow).snd'.prod (snd block encRow))
  let apply := mapWithInput (f := fun (s : (System × Option Row) × Row) e => clear s.2 e)
    outer.fst' each
  exact optionElimWithInput (body := fun (s : System × Option Row) p => s.1.map (clear p))
    (snd encSystem (encOption encRow)) ((map drop_poly).comp (fst encSystem (encOption encRow))) apply

theorem substitute_poly : ComputableInPolyTime
    (fun p : Row × Row => substitute p.1 p.2) (encPair encRow encRow) encRow := by
  let input := encPair encRow encRow
  let p := fst encRow encRow
  let e := snd encRow encRow
  let divide : ComputableInPolyTime (fun p : F × F => p.1 / p.2) Pair E :=
    ComputableInPolyTime.of_finite _
  let scale := divide.comp ((lead_poly.comp e).prod (lead_poly.comp p))
  let pair := (const (encOut := E) 1).prod scale
  let zipped := (zip E E).comp ((tail_poly.comp e).prod (tail_poly.comp p))
  let base := fst input Pair
  let item := snd input Pair
  let transform := combine_poly.comp ((pair.comp base).prod item)
  let coefficients := mapWithInput
    (f := fun (p : Row × Row) term => combine 1 (lead p.2 / lead p.1) term) zipped transform
  let rhs := combine_poly.comp (pair.prod ((rhs_poly.comp e).prod (rhs_poly.comp p)))
  exact rowMk_poly.comp (coefficients.prod rhs)

end CanonicalResidual.ModThreeDense
