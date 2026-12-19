import ResidualPhaseChoiceHellyCritical
import ResidualPhaseChoiceHellyAnchoredNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State)
open BinaryAffine (Lit)
open Anchored (Data Triple)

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

set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

theorem all_triples_poly {α β : Type} {K : α ↪ List Bool} {N : β ↪ List Bool}
    {items : α → List β} {test : α → β × β × β → Bool}
    (itemsTime : ComputableInPolyTime items K (encList N))
    (testTime : ComputableInPolyTime (fun a : α × (β × β × β) => test a.1 a.2) (encPair K (encPair N (encPair N N))) B) :
    ComputableInPolyTime (fun a => (items a).all fun x => (items a).all fun y => (items a).all fun z => test a (x,y,z)) K B := by
  let K1 := encPair K N
  let K2 := encPair K1 N
  let info := fst K2 N
  let x := info.fst'.snd'
  let y := info.snd'
  let z := snd K2 N
  have tested := testTime.comp (info.fst'.fst'.prod (x.prod (y.prod z)))
  have third := allWithInput (test := fun (p : (α × β) × β) z => test p.1.1 (p.1.2,p.2,z))
    (itemsTime.comp (fst K1 N).fst') tested
  have second := allWithInput (test := fun (p : α × β) y => (items p.1).all fun z => test p.1 (p.2,y,z))
    (itemsTime.comp (fst K N)) third
  exact allWithInput (test := fun (a : α) x => (items a).all fun y => (items a).all fun z => test a (x,y,z))
    itemsTime second

private theorem excludes_poly : ComputableInPolyTime (fun p : (Relation × Domain) × Choice × Witnesses =>
    excludes p.1 p.2.1 p.2.2) (encPair Q (encPair V Z)) B := by
  let base := fst Q (encPair V Z)
  let fields := snd Q (encPair V Z)
  let a := fields.fst'
  let w := fields.snd'
  have x := Anchored.supports_poly.comp (base.prod (w.fst'.prod a))
  have y := Anchored.supports_poly.comp (base.prod (w.snd'.fst'.prod a))
  have z := Anchored.supports_poly.comp (base.prod (w.snd'.snd'.prod a))
  exact bool_and' (bool_and' (bool_not.comp x) y) z

theorem private_witnesses_poly : ComputableInPolyTime (fun p : (Relation × Domain) × Triple × Witnesses =>
    privateWitnesses p.1 p.2.1 p.2.2) (encPair Q (encPair W Z)) B := by
  let base := fst Q (encPair W Z)
  let fields := snd Q (encPair W Z)
  let a := fields.fst'
  let w := fields.snd'
  have mx := excludes_poly.comp (base.prod (a.fst'.prod w))
  have my := excludes_poly.comp (base.prod (a.snd'.fst'.prod (w.snd'.fst'.prod (w.fst'.prod w.snd'.snd'))))
  have mz := excludes_poly.comp (base.prod (a.snd'.snd'.prod (w.snd'.snd'.prod (w.fst'.prod w.snd'.fst'))))
  exact bool_and' (bool_and' mx my) mz

private theorem meets_poly : ComputableInPolyTime (fun p : (Relation × Domain) × Witnesses × Choice =>
    meets p.1 p.2.1 p.2.2) (encPair Q (encPair Z V)) B := by
  let base := fst Q (encPair Z V)
  let fields := snd Q (encPair Z V)
  let a := fields.snd'
  let w := fields.fst'
  have x := Anchored.supports_poly.comp (base.prod (w.fst'.prod a))
  have y := Anchored.supports_poly.comp (base.prod (w.snd'.fst'.prod a))
  have z := Anchored.supports_poly.comp (base.prod (w.snd'.snd'.prod a))
  exact bool_and' (bool_and' x y) z

theorem fits_triple_poly : ComputableInPolyTime (fun p : (Relation × Domain) × Lit × Triple =>
    fitsTriple p.1 p.2.1 p.2.2) (encPair Q (encPair L W)) B := by
  let base := fst Q (encPair L W)
  let fields := snd Q (encPair L W)
  let w := fields.fst'
  let t := fields.snd'
  have a := Anchored.supports_poly.comp (base.prod (w.prod t.fst'))
  have b := Anchored.supports_poly.comp (base.prod (w.prod t.snd'.fst'))
  have c := Anchored.supports_poly.comp (base.prod (w.prod t.snd'.snd'))
  exact bool_and' (bool_and' a b) c

theorem keep_tail_poly : ComputableInPolyTime (fun p : Job × Choice => keepTail p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair Y V) B := by
  let job := fst Y V
  let a := snd Y V
  have around := Anchored.around_poly.comp ((job.fst'.snd'.fst'.prod job.snd'.fst').prod a)
  have supports := meets_poly.comp (job.fst'.fst'.prod (job.snd'.snd'.prod a))
  exact bool_and' around supports

theorem covers_poly : ComputableInPolyTime (fun p : Job => covers p.1 p.2.1 p.2.2) Y B := by
  let base := fst Y L
  let w := snd Y L
  have fits := fits_triple_poly.comp (base.fst'.fst'.prod (w.prod base.snd'.fst'))
  let fields := fst (encPair Y L) V
  let offer := snd (encPair Y L) V
  have needs := keep_tail_poly.comp (fields.fst'.prod offer)
  have support := Anchored.supports_poly.comp (fields.fst'.fst'.fst'.prod (fields.snd'.prod offer))
  have every := allWithInput (test := fun (p : Job × Lit) a => !keepTail p.1.1 p.1.2.1 p.1.2.2 a ||
    Anchored.supports p.1.1.1 p.2 a) base.fst'.snd'.snd' (bool_or' (bool_not.comp needs) support)
  exact anyWithInput (test := fun (p : Job) w => fitsTriple p.1.1 w p.2.1 && p.1.2.2.all
    (fun a => !keepTail p.1 p.2.1 p.2.2 a || Anchored.supports p.1.1 w a))
    (fst X (encPair W Z)).fst'.snd'.fst' (bool_and' fits every)

theorem check_witnesses_poly : ComputableInPolyTime (fun p : Job => checkWitnesses p.1 p.2.1 p.2.2) Y B := by
  let read := (fst X (encPair W Z)).fst'.prod (snd X (encPair W Z))
  exact bool_or' (bool_not.comp (private_witnesses_poly.comp read)) covers_poly

theorem check_triple_poly : ComputableInPolyTime (fun p : Data × Triple => checkTriple p.1 p.2) A B := by
  let d := fst X W
  let t := snd X W
  let fields := fst A Z
  let z := snd A Z
  have linked := Anchored.linked_poly.comp (d.snd'.fst'.prod t)
  have witnesses := check_witnesses_poly.comp (fields.fst'.prod (fields.snd'.prod z))
  exact bool_or' (bool_not.comp linked) (all_triples_poly d.fst'.snd'.fst' witnesses)

theorem anchors_poly : ComputableInPolyTime anchors X Vs := by
  let d := fst X V
  let context := fst (encPair X V) L
  let w := snd (encPair X V) L
  have support := Anchored.supports_poly.comp (context.fst'.fst'.prod (w.prod context.snd'))
  have constrains := anyWithInput (test := fun (p : Data × Choice) w => !Anchored.supports p.1.1 w p.2)
    d.fst'.snd'.fst' (bool_not.comp support)
  exact filterWithInput (test := fun (p : Data) a => constraining p a) (snd Q (encPair T Vs)).snd' constrains

theorem trim_poly : ComputableInPolyTime trim X X :=
  (fst Q (encPair T Vs)).prod ((snd Q (encPair T Vs)).fst'.prod anchors_poly)

theorem check_poly : ComputableInPolyTime check X B := by
  have active : ComputableInPolyTime checkActive X B := all_triples_poly (snd Q (encPair T Vs)).snd' check_triple_poly
  exact active.comp trim_poly

theorem critical_poly : ComputableInPolyTime (fun p : State × Domain => critical p.1 p.2) P B := by
  let before := (fst S D).snd'.prod (snd S D)
  let projected := snd Q S
  have data := (fst Q S).prod (projected.snd'.prod (ChoicePair.options_poly.comp projected.fst'))
  exact check_poly.comp (data.comp (before.prod ChoiceHelly.project_poly))

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P B :=
  bool_or' (bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3))
    (bool_not.comp Local.badLocal_poly)) critical_poly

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical
