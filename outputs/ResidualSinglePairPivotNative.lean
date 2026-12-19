import ResidualSinglePairPivot
import ResidualBoundedPivotNative

/-! The loop has at most one round per input clause, with no growth in encoded state size. -/
namespace CanonicalResidual.SinglePairPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool := by
  let test (b : Bool) := unary_le' ((length_list encRow).comp (BoundedPivot.phase_poly b)) (const 1)
  apply ((test false).ite (test true) (const false)).of_enc_eq
  intro p
  simp only [Function.comp_apply,eligible]
  cases decide ((BoundedPivot.phase p false).length ≤ 1) <;> rfl

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => eligible (f,v))
    (CNF.computableInPolyTime_vars encNat) eligible_poly

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  optionElimWithInput (body := fun f v => BoundedPivot.output (f,v)) pick_poly id'
    BoundedPivot.output_poly

private def framedLiteral (l : Literal Nat) : Nat := 4 * (encLit l).length + 2

private theorem row_encoding (r : Clause Nat) : 2 * (encRow r).length = (r.map framedLiteral).sum := by
  change 2 * (encList encLit r).length = _
  rw [length_encList]
  induction r with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,framedLiteral] at ih ⊢
    omega

theorem formula_encoding (f : CNF Nat) :
    (encCNF f).length = f.length + (f.flatten.map framedLiteral).sum := by
  change (encList encRow f).length = _
  rw [length_encList]
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have row := row_encoding r
    simp only [List.length_cons,List.flatten_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private theorem sum_mono {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem output_encoding (p : BoundedPivot.Input) (ok : eligible p = true) :
    (encCNF (BoundedPivot.output p)).length ≤ (encCNF p.1).length := by
  have pack := (output_flatten p ok).trans (List.filter_sublist (l := p.1.flatten)).subperm
  obtain ⟨xs,order,sub⟩ := pack
  rw [formula_encoding,formula_encoding,← (order.map framedLiteral).sum_nat]
  exact Nat.add_le_add (output_rows p ok) (sum_mono (sub.map framedLiteral))

theorem reduce_encoding (f : CNF Nat) : (encCNF (reduce f)).length ≤ (encCNF f).length := by
  obtain ⟨xs,order,sub⟩ := reduce_flatten f
  rw [formula_encoding,formula_encoding,← (order.map framedLiteral).sum_nat]
  exact Nat.add_le_add (reduce_rows f) (sum_mono (sub.map framedLiteral))

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  (iterate_spec (length_list encRow) id' reduce_poly
    (fun f _ g => (encCNF g).length ≤ (encCNF f).length)
    (fun _ => le_rfl) (fun _ _ g _ ok => (reduce_encoding g).trans ok)
    PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.SinglePairPivot

#print axioms CanonicalResidual.SinglePairPivot.reduce_encoding
#print axioms CanonicalResidual.SinglePairPivot.prepare_poly
