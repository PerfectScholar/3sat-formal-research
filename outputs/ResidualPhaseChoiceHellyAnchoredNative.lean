import ResidualPhaseChoiceHellyAnchored
import ResidualPhaseChoiceHellyLocalNative
import ResidualWideRelativeHellyEliminationNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev W := encPair V E
private abbrev Vs := encList V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev X := encPair Q (encPair T Vs)

set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

theorem supports_poly : ComputableInPolyTime (fun p : (Relation × Domain) × BinaryAffine.Lit × Choice =>
    supports p.1 p.2.1 p.2.2) (encPair Q (encPair L V)) B := by
  let q := fst Q (encPair L V)
  let a := snd Q (encPair L V)
  have selected := ChoicePair.offer_poly.comp (q.snd'.prod a.fst')
  exact ChoicePair.allowed_poly.comp (q.fst'.prod (selected.prod a.snd'))

private theorem distinct_link_poly : ComputableInPolyTime (fun p : Relation × Choice × Choice =>
    distinctLink p.1 p.2.1 p.2.2) (encPair T E) B := by
  let pair := snd T E
  exact bool_and' (bne pair.fst'.fst' pair.snd'.fst') ChoicePair.allowed_poly

theorem linked_poly : ComputableInPolyTime (fun p : Relation × Triple => linked p.1 p.2)
    (encPair T W) B := by
  let r := fst T W
  let t := snd T W
  have ab := distinct_link_poly.comp (r.prod (t.fst'.prod t.snd'.fst'))
  have ac := distinct_link_poly.comp (r.prod (t.fst'.prod t.snd'.snd'))
  have bc := distinct_link_poly.comp (r.prod t.snd')
  exact bool_and' (bool_and' ab ac) bc

theorem around_poly : ComputableInPolyTime (fun p : (Relation × Triple) × Choice => around p.1.1 p.1.2 p.2)
    (encPair (encPair T W) V) B := by
  let data := fst (encPair T W) V
  let t := data.snd'
  let x := snd (encPair T W) V
  have ax := coherent_choices_poly.comp (data.fst'.prod (t.fst'.prod x))
  have bx := coherent_choices_poly.comp (data.fst'.prod (t.snd'.fst'.prod x))
  have cx := coherent_choices_poly.comp (data.fst'.prod (t.snd'.snd'.prod x))
  exact bool_and' (bool_and' ax bx) cx

theorem check_triple_poly : ComputableInPolyTime (fun p : Data × Triple => checkTriple p.1 p.2) (encPair X W) B := by
  let d := fst X W
  let t := snd X W
  let key := d.snd'.fst'.prod t
  let pool := d.snd'.snd'
  let x := snd (encPair X W) V
  have near := filterWithInput (test := fun (p : Data × Triple) x => around p.1.2.1 p.2 x)
    pool (around_poly.comp ((key.comp (fst (encPair X W) V)).prod x))
  have helly := WideRelativeCompletion.PairCompatibility.Helly.scan_poly supports_poly
  have tested := helly.comp (d.fst'.prod (d.fst'.snd'.fst'.prod near))
  exact bool_or' (bool_not.comp (linked_poly.comp key)) tested

theorem check_poly : ComputableInPolyTime check X B := by
  let I := encPair X V
  let J := encPair I V
  let info := fst J V
  let a := info.fst'.snd'
  let b := info.snd'
  let c := snd J V
  have tested := check_triple_poly.comp (info.fst'.fst'.prod (a.prod (b.prod c)))
  have third := allWithInput (test := fun (p : (Data × Choice) × Choice) c => checkTriple p.1.1 (p.1.2,p.2,c))
    (fst I V).fst'.snd'.snd' tested
  have second := allWithInput (test := fun (p : Data × Choice) b => p.1.2.2.all fun c => checkTriple p.1 (p.2,b,c))
    (fst X V).snd'.snd' third
  exact allWithInput (test := fun (p : Data) a => p.2.2.all fun b => p.2.2.all fun c => checkTriple p (a,b,c))
    (snd Q (encPair T Vs)).snd' second

theorem anchored_poly : ComputableInPolyTime (fun p : State × Domain => anchored p.1 p.2) P B := by
  let before := (fst S D).snd'.prod (snd S D)
  let projected := snd Q S
  have data := (fst Q S).prod (projected.snd'.prod (ChoicePair.options_poly.comp projected.fst'))
  exact check_poly.comp (data.comp (before.prod ChoiceHelly.project_poly))

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P B :=
  bool_or' (bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3))
    (bool_not.comp Local.badLocal_poly)) anchored_poly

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored
