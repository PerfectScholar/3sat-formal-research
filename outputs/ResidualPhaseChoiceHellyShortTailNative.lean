import ResidualPhaseChoiceHellyShortTail
import ResidualPhaseChoiceHellyCriticalNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev W := encPair V E
private abbrev Z := encPair L (encPair L L)
private abbrev Vs := encList V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev X := encPair Q (encPair T Vs)
private abbrev A := encPair X W
private abbrev Y := encPair X (encPair W Z)
private abbrev Job := Data × Triple × Witnesses

set_option maxHeartbeats 3900000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

theorem narrow_poly : ComputableInPolyTime (fun p : Job => narrow p.1 p.2.1 p.2.2) Y X := by
  let data := fst X (encPair W Z)
  let fields := fst Y L
  let w := snd Y L
  let base := data.fst'
  have value := Critical.fits_triple_poly.comp (fields.fst'.fst'.prod (w.prod fields.snd'.fst'))
  have kept := filterWithInput (test := fun (p : Job) w => fitsTriple p.1.1 w p.2.1) base.snd'.fst' value
  have tail := filterWithInput (test := fun (p : Job) a => keepTail p.1 p.2.1 p.2.2 a)
    data.snd'.snd' Critical.keep_tail_poly
  exact (base.fst'.prod (kept.prod base.snd'.snd')).prod (data.snd'.fst'.prod tail)

private theorem coherence_poly : ComputableInPolyTime (fun p : Data × Triple => coherence p.1 p.2) A B := by
  let relation := (fst X W).snd'.fst'
  let t := snd X W
  let a := t.fst'
  let b := t.snd'.fst'
  let c := t.snd'.snd'
  have ab := coherent_choices_poly.comp (relation.prod (a.prod b))
  have ac := coherent_choices_poly.comp (relation.prod (a.prod c))
  have bc := coherent_choices_poly.comp (relation.prod (b.prod c))
  exact bool_and' (bool_and' ab ac) bc

private theorem admits_poly : ComputableInPolyTime (fun p : Data × Triple => admits p.1 p.2) A B := by
  let fields := fst A L
  let w := snd A L
  have good := Critical.fits_triple_poly.comp (fields.fst'.fst'.prod (w.prod fields.snd'))
  have possible := anyWithInput (test := fun (p : Data × Triple) w => fitsTriple p.1.1 w p.2)
    (fst X W).fst'.snd'.fst' good
  exact bool_or' (bool_not.comp coherence_poly) possible

theorem short_poly : ComputableInPolyTime short X B := by
  let menu := (fst Q (encPair T Vs)).snd'.fst'
  have empty : ComputableInPolyTime (fun l : List Lit => l.isEmpty) (encList L) B := by fun_prop
  exact bool_and' (bool_not.comp (empty.comp menu)) (Critical.all_triples_poly (snd Q (encPair T Vs)).snd' admits_poly)

theorem resolves_poly : ComputableInPolyTime (fun p : Job => resolves p.1 p.2.1 p.2.2) Y B := by
  let menu := (fst X Y).fst'.snd'.fst'
  have small := unary_le' ((length_list L).comp menu) (const 3)
  have handled := small.ite (short_poly.comp (fst X Y)) (Critical.covers_poly.comp (snd X Y))
  apply (handled.comp (narrow_poly.prod id')).of_enc_eq
  intro p
  by_cases width : (narrow p.1 p.2.1 p.2.2).1.2.1.length ≤ 3 <;>
    simp [resolves,width]

theorem private_pool_poly : ComputableInPolyTime (fun p : Data × Triple => privatePool p.1 p.2) A (encList L) := by
  let data := fst A L
  let base := data.fst'.fst'
  let t := data.snd'
  let w := snd A L
  have a := Anchored.supports_poly.comp (base.prod (w.prod t.fst'))
  have b := Anchored.supports_poly.comp (base.prod (w.prod t.snd'.fst'))
  have c := Anchored.supports_poly.comp (base.prod (w.prod t.snd'.snd'))
  exact filterWithInput (test := fun (p : Data × Triple) w => !supports p.1.1 w p.2.1 &&
    supports p.1.1 w p.2.2.1 && supports p.1.1 w p.2.2.2) (fst X W).fst'.snd'.fst'
    (bool_and' (bool_and' (bool_not.comp a) b) c)

theorem check_triple_with_poly {solve : Data → Triple → Witnesses → Bool}
    (solveTime : ComputableInPolyTime (fun p : Job => solve p.1 p.2.1 p.2.2) Y B) :
    ComputableInPolyTime (fun p : Data × Triple => checkTripleWith solve p.1 p.2) A B := by
  let d := fst X W
  let t := snd X W
  let a := t.fst'
  let b := t.snd'.fst'
  let c := t.snd'.snd'
  let M := encList L
  let J := encPair A (encPair M (encPair M M))
  let I := encPair J L
  let K := encPair I L
  let Rows := List Lit × List Lit × List Lit
  let Input := (Data × Triple) × Rows
  have secondPool := private_pool_poly.comp (d.prod (b.prod (a.prod c)))
  have thirdPool := private_pool_poly.comp (d.prod (c.prod (a.prod b)))
  let args := id'.prod (private_pool_poly.prod (secondPool.prod thirdPool))
  let fields := fst K L
  let ctx := fields.fst'.fst'.fst'
  let x := fields.fst'.snd'
  let y := fields.snd'
  let z := snd K L
  have valid := solveTime.comp (ctx.fst'.prod (ctx.snd'.prod (x.prod (y.prod z))))
  have third := allWithInput (test := fun (p : (Input × Lit) × Lit) z => solve p.1.1.1.1 p.1.1.1.2 (p.1.2,p.2,z))
    (fst I L).fst'.snd'.snd'.snd' valid
  have second := allWithInput (test := fun (p : Input × Lit) y => p.1.2.2.2.all fun z =>
    solve p.1.1.1 p.1.1.2 (p.2,y,z)) (fst J L).snd'.snd'.fst' third
  have first := allWithInput (test := fun (p : Input) x => p.2.2.1.all fun y => p.2.2.2.all fun z =>
    solve p.1.1 p.1.2 (x,y,z)) (snd A (encPair M (encPair M M))).fst' second
  have linked := Anchored.linked_poly.comp (d.snd'.fst'.prod t)
  exact bool_or' (bool_not.comp linked) (first.comp args)

theorem check_triple_poly : ComputableInPolyTime (fun p : Data × Triple => checkTriple p.1 p.2) A B :=
  check_triple_with_poly resolves_poly

theorem check_with_poly {solve : Data → Triple → Witnesses → Bool}
    (solveTime : ComputableInPolyTime (fun p : Job => solve p.1 p.2.1 p.2.2) Y B) :
    ComputableInPolyTime (checkWith solve) X B :=
  (Critical.all_triples_poly (snd Q (encPair T Vs)).snd' (check_triple_with_poly solveTime)).comp Critical.trim_poly

theorem check_poly : ComputableInPolyTime check X B := check_with_poly resolves_poly

theorem refined_with_poly {solve : Data → Triple → Witnesses → Bool}
    (solveTime : ComputableInPolyTime (fun p : Job => solve p.1 p.2.1 p.2.2) Y B) :
    ComputableInPolyTime (fun p : State × Domain => refinedWith solve p.1 p.2) P B := by
  let before := (fst S D).snd'.prod (snd S D)
  let projected := snd Q S
  have data := (fst Q S).prod (projected.snd'.prod (ChoicePair.options_poly.comp projected.fst'))
  exact (check_with_poly solveTime).comp (data.comp (before.prod ChoiceHelly.project_poly))

theorem refined_poly : ComputableInPolyTime (fun p : State × Domain => refined p.1 p.2) P B :=
  refined_with_poly resolves_poly

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P B :=
  bool_or' (bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3))
    (bool_not.comp Local.badLocal_poly)) refined_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  have found : ComputableInPolyTime pick S (encOption D) := findWithInput (fst G T) eligible_poly
  have work := optionElimWithInput (body := project) found id' ChoiceHelly.project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simp [advance,empty]
  cases h : pick s with
  | none => simp [advance,empty,h]
  | some r => simpa [advance,empty,h] using project_bits s r

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem finish_poly : ComputableInPolyTime finish S (encOption B) := ChoicePair.decideResidual_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail
