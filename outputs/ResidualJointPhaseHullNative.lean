import ResidualJointPhaseHull
import ResidualJointPhaseSelectionNative

/-! Native polynomial bounds for the finite vocabulary and exact recognition. -/
namespace CanonicalResidual.JointPhaseHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open JointPhaseCover (Phases covers covers_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encPhases := encList encCNF

private theorem flatten_poly {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (List.flatten (α := A)) (encList (encList enc)) (encList enc) := by
  simpa only [List.flatMap_id'] using
    (flatMapWithInput (f := fun (_ : List (List A)) row => row) id'
      (snd (encList (encList enc)) (encList enc)))

theorem vocabulary_poly : ComputableInPolyTime vocabulary encPhases encRow :=
  (AutarkyProfile.dedup_poly encLit).comp ((flatten_poly encLit).comp (flatten_poly encRow))

private theorem unaryRows_poly : ComputableInPolyTime unaryRows encRow encCNF :=
  cons' (const []) (map (cons' (id' (encIn := encLit)) (const [])))

private theorem pairedRows_poly : ComputableInPolyTime pairedRows encRow encCNF := by
  let args := encPair encRow encLit
  have pair : ComputableInPolyTime (fun p : (List (Literal Nat) × Literal Nat) × Literal Nat =>
      [p.1.2,p.2]) (encPair args encLit) encRow :=
    cons' (fst args encLit).snd' (cons' (snd args encLit) (const []))
  exact flatMapWithInput id' (mapWithInput (fst encRow encLit) pair)

private abbrev CommonInput := Phases × Clause Nat
private abbrev encCommon := encPair encPhases encRow

private theorem commonQuery_poly :
    ComputableInPolyTime (fun p : CommonInput × CNF Nat => (p.2,[p.1.2]))
      (encPair encCommon encCNF) (encPair encCNF encCNF) := by
  have unit : ComputableInPolyTime (fun r : Clause Nat => [r]) encRow encCNF :=
    cons' (encA := encRow) id' (const [])
  have row : ComputableInPolyTime (fun p : CommonInput × CNF Nat => p.1.2)
      (encPair encCommon encCNF) encRow :=
    (fst encCommon encCNF).snd'
  exact (snd encCommon encCNF).prod (unit.comp' row)

theorem common_poly : ComputableInPolyTime (fun p : CommonInput => common p.1 p.2)
    encCommon encBool := by
  unfold common
  exact allWithInput (encIn := encCommon) (encA := encCNF)
    (test := fun (p : CommonInput) f => JointPivot.implies (f,[p.2]))
    (list := Prod.fst) (fst encPhases encRow) (JointPivot.implies_poly.comp' commonQuery_poly)

theorem units_poly : ComputableInPolyTime units encPhases encCNF :=
  filterWithInput (unaryRows_poly.comp vocabulary_poly) common_poly

theorem hull_poly : ComputableInPolyTime hull encPhases encCNF :=
  filterWithInput ((listAppend' unaryRows_poly pairedRows_poly).comp vocabulary_poly) common_poly

theorem checked_poly : ComputableInPolyTime checked encPhases (encOption encCNF) := by
  have unitTest := covers_poly.comp (units_poly.prod id')
  have hullTest := covers_poly.comp (hull_poly.prod id')
  have nonePoly : ComputableInPolyTime (fun _ : Phases => (none : Option (CNF Nat))) encPhases
      (encOption encCNF) := const none
  exact SemanticJointPivot.allBinary_poly.ite
    (unitTest.ite ((optionSome encCNF).comp units_poly)
      (hullTest.ite ((optionSome encCNF).comp hull_poly) nonePoly)) nonePoly

end CanonicalResidual.JointPhaseHull

#print axioms CanonicalResidual.JointPhaseHull.checked_poly
