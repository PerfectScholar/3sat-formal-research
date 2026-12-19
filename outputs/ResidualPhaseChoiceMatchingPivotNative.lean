import ResidualPhaseChoiceMatchingPivot
import ResidualSemanticSupportChoiceMatchingNative
import ResidualPhaseChoiceTripleExtensionNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryAffine (Lit)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev A := encPair D L
private abbrev O := encOption B
private abbrev M := encList (encList V)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private theorem readable : ChoiceMatching.Relations.Readable T allowed := by
  let f := fst (encPair T V) V
  exact allowed_poly.comp (f.fst'.prod (f.snd'.prod (snd (encPair T V) V)))

theorem checked_poly : ComputableInPolyTime checked S (encOption M) := by
  let ds := fst G T
  let rel := snd G T
  let ts := (ChoiceMatching.Relations.tags_poly readable).comp (rel.prod (options_poly.comp ds))
  let gate := (ChoiceMatching.Relations.verified_poly readable).comp (rel.prod ts)
  let result := (optionSome M).comp (ChoiceMatching.lists_poly.comp (ts.prod ds))
  exact gate.ite result (const none)

theorem matchAttempt_poly : ComputableInPolyTime matchAttempt S O :=
  optionMapWithInput (f := fun (_ : State) colors => ChoiceMatching.decideMatch colors)
    checked_poly (ChoiceMatching.decideMatch_poly.comp (snd S M))

private theorem trim_poly :
    ComputableInPolyTime (fun p : (Relation × Pin) × Domain => trim p.1.1 p.1.2 p.2)
      (encPair (encPair T A) D) D := by
  let k := encPair T A
  let i := encPair k D
  let args := fst i L
  let pinning := args.fst'.snd'
  let a := offer_poly.comp pinning
  let b := offer_poly.comp (args.snd'.prod (snd i L))
  let accept := allowed_poly.comp (args.fst'.fst'.prod (a.prod b))
  have candidates := filterWithInput (test := fun (p : (Relation × Pin) × Domain) x =>
    allowed p.1.1 (offer p.1.2.1 p.1.2.2) (offer p.2 x)) (snd k D).fst' accept
  exact candidates.prod (snd k D).snd'

theorem pin_poly : ComputableInPolyTime (fun p : State × Pin => pin p.1 p.2) (encPair S A) S := by
  let i := encPair S A
  let p := snd S A
  let rel := (fst S A).snd'
  let frontier := others_poly.comp ((fst S A).fst'.prod p.fst')
  let context := rel.prod p
  have rows := mapWithInput (f := fun (p : State × Pin) d => trim p.1.2 p.2 d)
    frontier (trim_poly.comp ((context.comp (fst i D)).prod (snd i D)))
  exact rows.prod rel

theorem branchAnswers_poly : ComputableInPolyTime (fun p : State × Domain => branchAnswers p.1 p.2)
    (encPair S D) (encList O) := by
  let k := encPair S D
  let f := fst k L
  let pinning := f.fst'.prod (f.snd'.prod (snd k L))
  exact mapWithInput (f := fun (p : State × Domain) x => matchAttempt (pin p.1 (p.2,x)))
    (snd S D).fst' (matchAttempt_poly.comp (pin_poly.comp pinning))

theorem summarize_poly : ComputableInPolyTime summarize (encList O) O := by
  let k := encList O
  have yes := contains (id' (encIn := k)) (const (encOut := O) (some true))
  have allNo := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    (id' (encIn := k)) (beq (snd k O) (const (encOut := O) (some false)))
  exact yes.ite (const (some true)) (allNo.ite (const (some false)) (const none))

theorem split_poly : ComputableInPolyTime (fun p : State × Domain => split p.1 p.2) (encPair S D) O :=
  summarize_poly.comp branchAnswers_poly

theorem pivotAttempt_poly : ComputableInPolyTime pivotAttempt S O :=
  findSome_poly (fst G T) split_poly

theorem attempt_poly : ComputableInPolyTime attempt S O := by
  have stop := (optionSome B).comp (snd S B)
  have machine := optionElimWithInput (body := fun (_ : State) b => some b) matchAttempt_poly pivotAttempt_poly stop
  exact machine.of_enc_eq (fun s => by cases h : matchAttempt s <;> simp [attempt,h])

theorem follow_poly : ComputableInPolyTime follow S O := by
  have hit := (optionSome B).comp (bool_not.comp (snd S B))
  have machine := optionElimWithInput (body := fun (_ : State) b => some (!b))
    attempt_poly TripleExtension.follow_poly hit
  exact machine.of_enc_eq (fun s => by cases h : attempt s <;> simp [follow,h])

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot
