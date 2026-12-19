import ResidualSemanticJointPivot
import ResidualJointPivotNative

/-! The semantic phase comparisons and the budget check run on framed binary CNFs. -/
namespace CanonicalResidual.SemanticJointPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encTag := encPair encCNF encUnary
private abbrev encPool := encList encCNF
private abbrev encTags := encList encTag
private abbrev encInput := PairProjection.encInput

private theorem earlier_poly : ComputableInPolyTime (fun p : Tagged × Tagged => earlier p.1 p.2)
    (encPair encTag encTag) encBool := by
  let len := length_list encRow
  let left := fst encTag encTag
  let right := snd encTag encTag
  let sizeL := len.comp left.fst'
  let sizeR := len.comp right.fst'
  exact bool_or' (unary_lt' sizeL sizeR) (bool_and' (beq sizeL sizeR) (unary_lt' left.snd' right.snd'))

private theorem removedBy_poly : ComputableInPolyTime (fun p : Tagged × Tagged => removedBy p.1 p.2)
    (encPair encTag encTag) encBool := by
  let left := fst encTag encTag
  let right := snd encTag encTag
  have forward := JointPivot.implies_poly.comp (left.fst'.prod right.fst')
  have backward := JointPivot.implies_poly.comp (right.fst'.prod left.fst')
  exact bool_and' forward (bool_or' (bool_not.comp backward) (earlier_poly.comp (right.prod left)))

private theorem keepTagged_poly : ComputableInPolyTime keepTagged encTags encTags := by
  let context := encPair encTags encTag
  have existsWeak := anyWithInput (test := fun (p : List Tagged × Tagged) q => removedBy p.2 q)
    (fst encTags encTag) (removedBy_poly.comp ((fst context encTag).snd'.prod (snd context encTag)))
  exact filterWithInput id' (bool_not.comp existsWeak)

theorem allBinary_poly : ComputableInPolyTime allBinary encPool encBool :=
  allWithInput (test := fun _ (f : CNF Nat) => f.all fun r => decide (r.length ≤ 2)) id'
    ((computableInPolyTime_all_length_le 2).comp (snd encPool encCNF))

theorem prune_poly : ComputableInPolyTime prune encPool encPool := by
  have semantic := (map (fst encCNF encUnary)).comp (keepTagged_poly.comp (zipIdx encCNF))
  exact allBinary_poly.ite semantic JointPivot.prune_poly

theorem phaseProduct_poly : ComputableInPolyTime phaseProduct encPool encUnary := by
  let len (i : Nat) := (length_list encRow).comp (JointPivot.slot_poly i)
  exact unary_mul' (unary_mul' (len 0) (len 1)) (unary_mul' (len 2) (len 3))

set_option maxHeartbeats 500000 in
theorem select_poly : ComputableInPolyTime select encInput encPool := by
  let semantic := prune_poly.comp JointPivot.pool_poly
  let syntactic := JointPivot.prune_poly.comp JointPivot.pool_poly
  let check := unary_le' (phaseProduct_poly.comp semantic) (phaseProduct_poly.comp syntactic)
  apply (check.ite semantic syntactic).of_enc_eq
  intro p
  simp only [select,Function.comp_apply,decide_eq_true_eq]

theorem summaryCount_poly : ComputableInPolyTime summaryCount encInput encUnary :=
  phaseProduct_poly.comp select_poly

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool :=
  unary_le' summaryCount_poly ((length_list encRow).comp PairProjection.localRows_poly)

set_option maxHeartbeats 800000 in
theorem output_poly : ComputableInPolyTime output encInput encCNF := by
  have clean : ComputableInPolyTime (fun f : CNF Nat => f.map List.dedup) encCNF encCNF :=
    map (AutarkyProfile.dedup_poly encLit)
  exact listAppend' PairProjection.outsideRows_poly (clean.comp (JointPivot.emit_poly.comp select_poly))

def tryPair (p : Input) : Option (CNF Nat) := if eligible p then some (output p) else none

theorem tryPair_poly : ComputableInPolyTime tryPair encInput (encOption encCNF) :=
  eligible_poly.ite ((optionSome encCNF).comp output_poly) (const none)

theorem tryPair_correct {p : Input} {g : CNF Nat} (found : tryPair p = some g) :
    g.length ≤ p.1.length ∧ ∀ a, g.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  by_cases checked : eligible p = true
  · have exactOutput : output p = g := by simpa [tryPair,checked] using found
    subst g
    exact ⟨output_rows checked,output_exact p⟩
  · simp [tryPair,checked] at found

end CanonicalResidual.SemanticJointPivot

#print axioms CanonicalResidual.SemanticJointPivot.prune_poly
#print axioms CanonicalResidual.SemanticJointPivot.tryPair_poly
#print axioms CanonicalResidual.SemanticJointPivot.tryPair_correct
