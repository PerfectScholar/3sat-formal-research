import ResidualPhaseChoiceHellyMaximalSupports
import ResidualPhaseChoiceHellyShortTailNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports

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
private abbrev Y := encPair X (encPair W Z)
private abbrev M := encPair L Vs
private abbrev Ms := encList M
private abbrev Ks := encList Vs
private abbrev Job := Data × Triple × Witnesses

set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private theorem support_on_poly : ComputableInPolyTime (fun p : ((Relation × Domain) × List Choice) × Lit =>
    supportOn p.1 p.2) (encPair (encPair Q Vs) L) Vs := by
  let input := encPair (encPair Q Vs) L
  let item := fst input V
  have linked := Anchored.supports_poly.comp (item.fst'.fst'.prod (item.snd'.prod (snd input V)))
  exact filterWithInput (test := fun (p : ((Relation × Domain) × List Choice) × Lit) a => supports p.1.1 p.2 a)
    (fst (encPair Q Vs) L).snd' linked

theorem tagged_poly : ComputableInPolyTime tagged X Ms := by
  let Qs := encPair Q Vs
  let F := encPair Qs R
  let Input := ((Relation × Domain) × List Choice) × List Lit
  let base := fst Q (encPair T Vs)
  have pool := (AutarkyProfile.dedup_poly V).comp (snd Q (encPair T Vs)).snd'
  have input := (base.prod pool).prod base.snd'.fst'
  let entry := fst F L
  let w := snd F L
  have row := w.prod (support_on_poly.comp (entry.fst'.prod w))
  have all := mapWithInput (f := fun (p : Input) w => (w,supportOn p.1 w)) (snd Qs R) row
  exact all.comp input

private theorem keys_poly : ComputableInPolyTime keys Ms Ks :=
  (AutarkyProfile.dedup_poly Vs).comp (map (snd L Vs))

private theorem strictly_extends_poly : ComputableInPolyTime (fun p : Signature × Signature => strictlyExtends p.1 p.2)
    (encPair Vs Vs) B := by
  let a := fst Vs Vs
  let b := snd Vs Vs
  let len := length_list V
  let ctx := fst (encPair Vs Vs) V
  have all := allWithInput (test := fun (p : Signature × Signature) v => p.2.contains v)
    a (contains ctx.snd' (snd (encPair Vs Vs) V))
  exact bool_and' (unary_lt' (len.comp a) (len.comp b)) all

theorem maxima_poly : ComputableInPolyTime maxima Ks Ks := by
  let K := encPair Ks Vs
  let read := fst K Vs
  have extended := anyWithInput (test := fun (p : List Signature × Signature) large => strictlyExtends p.2 large)
    (fst Ks Vs) (strictly_extends_poly.comp (read.snd'.prod (snd K Vs)))
  exact filterWithInput (test := fun (xs : List Signature) s => !(xs.any (strictlyExtends s))) id' (bool_not.comp extended)

private theorem representative_poly : ComputableInPolyTime (fun p : Tagged × Signature => representative p.1 p.2)
    (encPair Ms Vs) (encOption L) := by
  let arg := encPair Ms Vs
  let rows := fst Ms Vs
  let s := (fst arg M).snd'
  let m := snd arg M
  have found := findWithInput (test := fun (p : Tagged × Signature) tag => tag.2 == p.2) rows (beq m.snd' s)
  exact optionMapWithInput found m.fst'

theorem retained_poly : ComputableInPolyTime retained X R := by
  let U := encOption L
  have toList : ComputableInPolyTime (fun p : Option Lit => p.toList) U R := by
    have one := cons' (snd U L) (const (encOut := R) [])
    exact (optionElimWithInput (body := fun (_ : Option Lit) x => [x]) id' (const (encOut := R) []) one).of_enc_eq
      (fun p => by cases p <;> rfl)
  have top := maxima_poly.comp keys_poly
  have chosen := flatMapWithInput (f := fun (xs : Tagged) s => (representative xs s).toList)
    top (toList.comp representative_poly)
  exact (chosen.comp tagged_poly).of_enc_eq (fun d => by rw [retained,List.filterMap_eq_flatMap_toList]; rfl)

theorem compress_poly : ComputableInPolyTime compress X X := by
  let d := fst Q (encPair T Vs)
  exact (d.fst'.prod (retained_poly.prod d.snd'.snd')).prod (snd Q (encPair T Vs))

theorem resolves_poly : ComputableInPolyTime (fun p : Job => resolves p.1 p.2.1 p.2.2) Y B := by
  let size := (length_list L).comp (fst Q (encPair T Vs)).snd'.fst'
  have guarded := (unary_le' size (const 3)).ite ShortTail.short_poly (const false)
  apply (guarded.comp (compress_poly.comp ShortTail.narrow_poly)).of_enc_eq
  intro p
  by_cases bound : (compress (narrow p.1 p.2.1 p.2.2)).1.2.1.length ≤ 3 <;> simp [resolves,bound]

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports
