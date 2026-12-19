import ResidualPhaseChoiceHellyProductGlobalExterior
import ResidualPhaseChoiceHellyProductGlobalFailureNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice)
open Anchored (Data)
open BinaryAffine (Lit)
open Barrier (encData)

set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary L
private abbrev VV := encList V
private abbrev T := encList (encPair V V)
private abbrev D := encPair R encUnary
private abbrev X := encData
private abbrev PV := encPair V V
private abbrev X2 := encPair X PV
private abbrev X1 := encPair X V
private abbrev O := encOption V

private theorem absorbs_poly : ComputableInPolyTime (fun p : Data × Choice × Choice => absorbs p.1 p.2.1 p.2.2)
    X2 B := by
  let p := fst X2 L
  let d := p.fst'
  let w := snd X2 L
  let old := p.snd'.fst'
  let keep := p.snd'.snd'
  have oldSupports := Anchored.supports_poly.comp (d.fst'.prod (w.prod old))
  have keepSupports := Anchored.supports_poly.comp (d.fst'.prod (w.prod keep))
  exact allWithInput (test := fun (p : Data × Choice × Choice) w =>
    Anchored.supports p.1.1 w p.2.1 || !Anchored.supports p.1.1 w p.2.2)
    (witnesses_poly.comp (fst X PV)) (bool_or' oldSupports (bool_not.comp keepSupports))

private theorem wins_poly : ComputableInPolyTime (fun p : Data × Choice × Choice => wins p.1 p.2.1 p.2.2) X2 B := by
  let data := fst X PV
  let label := (snd X PV).fst'
  let keep := (snd X PV).snd'
  let p := fst X2 V
  let old := snd X2 V
  let inClass := beq (class_of_poly.comp (data.prod keep)) label
  have elsewhere := bne (class_of_poly.comp (p.fst'.prod old)) p.snd'.fst'
  have includes := absorbs_poly.comp (p.fst'.prod (old.prod p.snd'.snd'))
  have all := allWithInput (test := fun (p : Data × Choice × Choice) old =>
    classOf p.1 old != p.2.1 || absorbs p.1 old p.2.2) (pool_poly.comp data) (bool_or' elsewhere includes)
  exact bool_and' inClass all

private theorem best_poly : ComputableInPolyTime (fun p : Data × Choice => best p.1 p.2) X1 O := by
  let p := fst X1 V
  let v := snd X1 V
  exact findWithInput (test := fun (p : Data × Choice) v => wins p.1 p.2 v)
    (pool_poly.comp (fst X V)) (wins_poly.comp (p.fst'.prod (p.snd'.prod v)))

private theorem best_for_poly : ComputableInPolyTime (fun p : Data × Choice => best p.1 (classOf p.1 p.2)) X1 O :=
  best_poly.comp ((fst X V).prod class_of_poly)

private theorem representative_poly : ComputableInPolyTime (fun p : Data × Choice => representative p.1 p.2) X1 V :=
  optionGetDWithInput best_for_poly (snd X V)

theorem collapse_poly : ComputableInPolyTime collapse X X := by
  have reps := mapWithInput (f := representative) pool_poly representative_poly
  have tail := (AutarkyProfile.dedup_poly V).comp reps
  let first := fst (encPair T D) (encPair T VV)
  let relation := (snd (encPair T D) (encPair T VV)).fst'
  exact first.prod (relation.prod tail)

private theorem ready_poly : ComputableInPolyTime ready X B := by
  have shapeCheck := shape_poly.comp (id'.prod tagged_poly)
  have present := optionElimWithInput (body := fun (_ : Data × Choice) (_ : Choice) => true)
    best_for_poly (const (encOut := B) false) (const (encOut := B) true)
  have isSome : ComputableInPolyTime (fun p : Data × Choice => (best p.1 (classOf p.1 p.2)).isSome) X1 B :=
    present.of_enc_eq (fun p => by cases best p.1 (classOf p.1 p.2) <;> rfl)
  have lists := allWithInput (test := fun (d : Data) a => (best d (classOf d a)).isSome) pool_poly isSome
  exact bool_and' shapeCheck lists

private theorem uncovered_poly : ComputableInPolyTime uncovered X B := by
  let p := fst (encPair X L) V
  let a := snd (encPair X L) V
  have no := bool_not.comp (Anchored.supports_poly.comp (p.fst'.fst'.prod (p.snd'.prod a)))
  have any := anyWithInput (test := fun (p : Data × Lit) a => !Anchored.supports p.1.1 p.2 a)
    (pool_poly.comp (fst X L)) no
  exact allWithInput (test := fun (d : Data) w => (pool d).any fun a => !Anchored.supports d.1 w a)
    witnesses_poly any

theorem run_poly : ComputableInPolyTime run X (encOption B) :=
  ready_poly.ite ((optionSome B).comp (uncovered_poly.comp collapse_poly)) (const none)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Exterior

