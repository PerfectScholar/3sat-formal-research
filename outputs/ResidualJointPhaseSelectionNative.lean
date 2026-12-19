import ResidualJointPhaseSelection
import ResidualSemanticJointPivotNative

/-! Fixed-size sublist search and streamed cover tests on the native binary encoding. -/
namespace CanonicalResidual.JointPhaseSelection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open JointPhaseCover (Phases covers_poly)
open PairProjection (Input)
open SemanticJointPivot (phaseProduct)

private abbrev encPhases := encList encCNF
private abbrev encChoices := encList encPhases
private abbrev encInput := PairProjection.encInput
private abbrev encRow := BatchBinary.encRow

theorem subchoices_poly (n : Nat) : ComputableInPolyTime (subchoices n) encPhases encChoices := by
  induction n with
  | zero => exact const [[]]
  | succ n ih =>
    let rest := ih.comp (tail (encA := encCNF))
    let context := encPair encPhases encCNF
    have add : ComputableInPolyTime (fun p : Phases × CNF Nat => (subchoices n p.1.tail).map (p.2 :: ·))
        context encChoices :=
      mapWithInput (rest.comp (fst encPhases encCNF))
        (cons' (fst context encPhases).snd' (snd context encPhases))
    have selected := optionElimWithInput (body := fun fs f => (subchoices n fs.tail).map (f :: ·))
      (ComputableInPolyTime.head? encCNF) (const ([] : List Phases)) add
    exact listAppend' rest selected

theorem covered_poly : ComputableInPolyTime (fun p : Phases × Phases => covered p.1 p.2)
    (encPair encPhases encPhases) encBool := by
  let input := encPair encPhases encPhases
  let checked := snd input encCNF
  let retained := (fst input encCNF).snd'
  have member := contains retained checked
  have semantic := covers_poly.comp (checked.prod retained)
  exact allWithInput (test := fun (p : Phases × Phases) f => p.2.contains f || JointPhaseCover.covers (f,p.2))
    (fst encPhases encPhases) (bool_or' member semantic)

theorem allowed_poly : ComputableInPolyTime allowed encPhases encChoices :=
  filterWithInput (subchoices_poly 4) covered_poly

private theorem minimum_poly : ComputableInPolyTime (fun p : List Phases × Phases => minimum p.1 p.2)
    (encPair encChoices encPhases) encBool := by
  let input := encPair encChoices encPhases
  let current := (fst input encPhases).snd'
  let other := snd input encPhases
  let cost := SemanticJointPivot.phaseProduct_poly
  exact bool_not.comp (anyWithInput
    (test := fun (p : List Phases × Phases) q => decide (phaseProduct q < phaseProduct p.2))
    (fst encChoices encPhases) (unary_lt' (cost.comp other) (cost.comp current)))

theorem best_poly : ComputableInPolyTime best encPhases (encOption encPhases) :=
  findWithInput (test := fun fs g => minimum (allowed fs) g) allowed_poly
    (minimum_poly.comp ((allowed_poly.comp (fst encPhases encPhases)).prod (snd encPhases encPhases)))

private theorem prefer_poly : ComputableInPolyTime prefer (encPair encPhases encPhases) encPhases := by
  let left := fst encPhases encPhases
  let right := snd encPhases encPhases
  let cost := SemanticJointPivot.phaseProduct_poly
  apply ((unary_le' (cost.comp left) (cost.comp right)).ite left right).of_enc_eq
  intro p
  simp only [prefer,Function.comp_apply,decide_eq_true_eq]

set_option maxHeartbeats 700000 in
theorem select_poly : ComputableInPolyTime select encInput encPhases := by
  let previous := SemanticJointPivot.select_poly
  let candidate := best_poly.comp JointPivot.pool_poly
  let joint := fst encInput encPhases
  let choice := snd encInput encPhases
  exact optionElimWithInput (body := fun p g => prefer (g,SemanticJointPivot.select p))
    candidate previous (prefer_poly.comp (choice.prod (previous.comp joint)))

theorem cost_poly : ComputableInPolyTime cost encInput encUnary :=
  SemanticJointPivot.phaseProduct_poly.comp select_poly

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool :=
  unary_le' cost_poly ((length_list encRow).comp PairProjection.localRows_poly)

set_option maxHeartbeats 800000 in
theorem output_poly : ComputableInPolyTime output encInput encCNF := by
  have clean : ComputableInPolyTime (fun f : CNF Nat => f.map List.dedup) encCNF encCNF :=
    map (AutarkyProfile.dedup_poly BatchBinary.encLit)
  exact listAppend' PairProjection.outsideRows_poly (clean.comp (JointPivot.emit_poly.comp select_poly))

end CanonicalResidual.JointPhaseSelection

#print axioms CanonicalResidual.JointPhaseSelection.best_poly
#print axioms CanonicalResidual.JointPhaseSelection.eligible_poly
#print axioms CanonicalResidual.JointPhaseSelection.output_poly
