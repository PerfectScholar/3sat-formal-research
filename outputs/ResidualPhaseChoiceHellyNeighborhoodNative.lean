import ResidualPhaseChoiceHellyNeighborhood
import ResidualPhaseChoiceHellyMaximalSupportsNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Domain State Relation)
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
private abbrev F := encPair Vs B
private abbrev O := encOption B
private abbrev A := encPair V O
private abbrev As := encList A
private abbrev Job := Data × Triple × Witnesses

set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

theorem neighbors_poly : ComputableInPolyTime (fun p : Data × Choice => neighbors p.1 p.2) (encPair X V) Vs := by
  let fields := fst (encPair X V) V
  let a := fields.snd'
  let b := snd (encPair X V) V
  have edge := coherent_choices_poly.comp (fields.fst'.snd'.fst'.prod (a.prod b))
  exact filterWithInput (test := fun (p : Data × Choice) x => coherent p.1.2.1 p.2 x) (fst X V).snd'.snd' edge

theorem has_witness_poly : ComputableInPolyTime (fun p : Data × List Choice => hasWitness p.1 p.2) (encPair X Vs) B := by
  let I := encPair X Vs
  let J := encPair I L
  let fields := fst J V
  let x := snd J V
  have tested := Anchored.supports_poly.comp (fields.fst'.fst'.fst'.prod (fields.snd'.prod x))
  have all := allWithInput (test := fun (p : (Data × List Choice) × Lit) x => supports p.1.1.1 p.2 x)
    (fst I L).snd' tested
  exact anyWithInput (test := fun (p : Data × List Choice) w => p.2.all (supports p.1.1 w))
    (fst X Vs).fst'.snd'.fst' all

theorem clique_poly : ComputableInPolyTime (fun p : Relation × List Choice => clique p.1 p.2) (encPair T Vs) B := by
  let I := encPair T Vs
  let fields := fst (encPair I V) V
  let a := fields.snd'
  let b := snd (encPair I V) V
  have pair := coherent_choices_poly.comp (fields.fst'.fst'.prod (a.prod b))
  have each := allWithInput (test := fun (p : (Relation × List Choice) × Choice) b => coherent p.1.1 p.2 b)
    (fst I V).snd' pair
  exact allWithInput (test := fun (p : Relation × List Choice) a => p.2.all (coherent p.1 a)) (snd T Vs) each

theorem review_poly : ComputableInPolyTime (fun p : Data × Choice => review p.1 p.2) (encPair X V) O := by
  let d := fst X Vs
  let ns := snd X Vs
  have closed := clique_poly.comp (d.snd'.fst'.prod ns)
  have answer := has_witness_poly.ite (const (encOut := O) (some true))
    (closed.ite (const (encOut := O) (some false)) (const (encOut := O) none))
  exact answer.comp ((fst X V).prod neighbors_poly)

theorem select_poly : ComputableInPolyTime select X (encOption A) := by
  have packets := mapWithInput (f := fun (d : Data) a => (a,review d a)) (snd Q (encPair T Vs)).snd'
    ((snd X V).prod review_poly)
  exact findWithInput (test := fun (_ : Data) p => p.2.isSome) packets (optionIsSome (snd X A).snd')

private theorem erase_poly : ComputableInPolyTime (fun p : List Choice × Choice => erase p.1 p.2) (encPair Vs V) Vs := by
  let I := encPair Vs V
  exact filterWithInput (test := fun (p : List Choice × Choice) x => x != p.2) (fst Vs V)
    (bne (snd I V) (fst I V).snd')

private theorem apply_review_poly : ComputableInPolyTime (fun p : List Choice × (Choice × Option Bool) => applyReview p.1 p.2)
    (encPair Vs A) F := by
  let I := encPair Vs A
  let fields := fst I B
  let old := fields.fst'
  let candidate := fields.snd'.fst'
  have remove := erase_poly.comp (old.prod candidate)
  have step := (snd I B).ite (remove.prod (const (encOut := B) false)) (old.prod (const (encOut := B) true))
  have result := optionElimWithInput (body := fun (p : List Choice × (Choice × Option Bool)) b =>
      if b then (erase p.1 p.2.1,false) else (p.1,true)) (snd Vs A).snd' ((fst Vs A).prod (const (encOut := B) false)) step
  exact result.of_enc_eq (fun p => by cases h : p.2.2 with | none => simp [applyReview,h] | some b => cases b <;> simp [applyReview,h])

theorem step_poly : ComputableInPolyTime (fun p : Data × Stage => step p.1 p.2) (encPair X F) F := by
  let d := fst X F
  let s := snd X F
  let input := d.fst'.prod (d.snd'.fst'.prod s.fst')
  have picked := select_poly.comp input
  have body := apply_review_poly.comp (((fst (encPair X F) A).snd'.fst').prod (snd (encPair X F) A))
  have next := optionElimWithInput (body := fun (p : Data × Stage) a => applyReview p.2.1 a) picked s body
  exact s.snd'.ite s next

theorem sweep_pool_poly : ComputableInPolyTime sweepPool X F := by
  let pool := (snd Q (encPair T Vs)).snd'
  have fuel := unary_succ.comp ((length_list V).comp pool)
  have initial := pool.prod (const (encOut := B) false)
  exact (iterateWith_spec id' fuel initial step_poly
    (fun d _ s => s.1.Sublist d.2.2) (fun _ => List.Sublist.refl _)
    (fun d _ s _ sub => (step_sublist d s).trans sub) initial.polyBounded_length
    (fun d _ s _ sub => by
      have bits : (Vs s.1).length ≤ (Vs d.2.2).length := length_encList_sublist V sub
      change (F s).length ≤ (F (d.2.2,false)).length
      simp only [length_encPair,encBool_apply,List.length_singleton]
      omega)).1

theorem inspect_poly : ComputableInPolyTime inspect X O := by
  have menuEmpty : ComputableInPolyTime (fun xs : List Lit => xs.isEmpty) R B := by fun_prop
  have poolEmpty : ComputableInPolyTime (fun xs : List Choice => xs.isEmpty) Vs B := by fun_prop
  have verdict := (snd Vs B).ite (const (encOut := O) (some false))
    ((poolEmpty.comp (fst Vs B)).ite (const (encOut := O) (some true)) (const (encOut := O) none))
  exact (menuEmpty.comp (fst Q (encPair T Vs)).snd'.fst').ite (const (some false)) (verdict.comp sweep_pool_poly)

theorem resolves_poly : ComputableInPolyTime (fun p : Job => resolves p.1 p.2.1 p.2.2) Y B := by
  let len := (length_list L).comp (fst Q (encPair T Vs)).snd'.fst'
  have large := beq inspect_poly (const (encOut := O) (some true))
  have choose := (unary_le' len (const 3)).ite ShortTail.short_poly large
  apply (choose.comp (MaximalSupports.compress_poly.comp ShortTail.narrow_poly)).of_enc_eq
  intro p
  by_cases h : (MaximalSupports.compress (narrow p.1 p.2.1 p.2.2)).1.2.1.length ≤ 3 <;> simp [resolves,h]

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood
