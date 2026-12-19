import ResidualPhaseChoiceMatchingComponents
import ResidualPhaseChoiceMatchingPivotNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open WideRelativeCompletion.Components.Answers (mergeAnswers)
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
private abbrev N := encList encNat
private abbrev NS := encList N
private abbrev O := encOption B
private abbrev OS := encList O

set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private theorem rowName_poly : ComputableInPolyTime (fun d : Domain => (d.2,true)) D L :=
  (unary_to_binary.comp (snd R encUnary)).prod (const true)

private theorem unary_poly : ComputableInPolyTime unary D R :=
  cons' rowName_poly (const [])

private theorem link_poly :
    ComputableInPolyTime (fun p : Domain × Domain => link p.1 p.2) (encPair D D) R :=
  cons' (rowName_poly.comp (fst D D)) (cons' (rowName_poly.comp (snd D D)) (const []))

theorem scaffold_poly : ComputableInPolyTime scaffold S C := by
  let ds := fst G T
  let positions := encPair S D
  let s := fst S D
  let d := snd S D
  let remaining := others_poly.comp (s.fst'.prod d)
  let near := neighbors_poly.comp ((s.snd'.prod d).prod remaining)
  have links := mapWithInput (f := fun (p : State × Domain) e => link p.2 e) near
    (link_poly.comp ((fst positions D).snd'.prod (snd positions D)))
  exact listAppend' ((map unary_poly).comp ds) (flatMapWithInput ds links)

theorem components_poly : ComputableInPolyTime components S NS := regions_poly.comp scaffold_poly

theorem piece_poly : ComputableInPolyTime (fun p : State × Names => piece p.1 p.2) (encPair S N) S := by
  let i := encPair S N
  let f := fst i D
  let d := snd i D
  have rows := filterWithInput (test := fun (p : State × Names) d => p.2.contains d.2)
    (fst S N).fst' (contains f.snd' (unary_to_binary.comp d.snd'))
  let g := fst i E
  let e := snd i E
  let first := contains g.snd' (unary_to_binary.comp e.fst'.fst')
  let second := contains g.snd' (unary_to_binary.comp e.snd'.fst')
  have edges := filterWithInput (test := fun (p : State × Names) e =>
    p.2.contains e.1.1 && p.2.contains e.2.1) (fst S N).snd' (bool_and' first second)
  exact rows.prod edges

private theorem drop_row_poly :
    ComputableInPolyTime (fun p : State × Domain => dropRow p.1 p.2) (encPair S D) S :=
  (others_poly.comp ((fst S D).fst'.prod (snd S D))).prod (fst S D).snd'

private theorem merge_poly : ComputableInPolyTime mergeAnswers OS O := by
  let lost := contains (id' (encIn := OS)) (const (encOut := O) (some false))
  let all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    (id' (encIn := OS)) (beq (snd OS O) (const (encOut := O) (some true)))
  exact lost.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem solveParts_poly :
    ComputableInPolyTime (fun p : State × List Names => solveParts p.1 p.2) (encPair S NS) O := by
  let k := encPair S NS
  let sub := piece_poly.comp ((fst k N).fst'.prod (snd k N))
  have answers := mapWithInput (f := fun (p : State × List Names) ns => MatchingPivot.attempt (piece p.1 ns))
    (snd S NS) (MatchingPivot.attempt_poly.comp sub)
  exact merge_poly.comp answers

attribute [local irreducible] solveParts components in
theorem componentAttempt_poly : ComputableInPolyTime componentAttempt S O := by
  unfold componentAttempt
  exact solveParts_poly.comp (id'.prod components_poly)

attribute [local irreducible] solveParts components dropRow MatchingPivot.pin in
theorem separatorAnswers_poly :
    ComputableInPolyTime (fun p : State × Domain => separatorAnswers p.1 p.2) (encPair S D) OS := by
  let k := encPair S D
  let data := encPair k NS
  let f := fst data L
  let x := snd data L
  let pinned := MatchingPivot.pin_poly.comp (f.fst'.fst'.prod (f.fst'.snd'.prod x))
  have work := solveParts_poly.comp (pinned.prod f.snd')
  have answers := mapWithInput (f := fun (p : (State × Domain) × List Names) x =>
    solveParts (MatchingPivot.pin p.1.1 (p.1.2,x)) p.2) (fst k NS).snd'.fst' work
  have catalogue : ComputableInPolyTime (fun p : State × Domain => (p,components (dropRow p.1 p.2))) k data :=
    id'.prod (components_poly.comp drop_row_poly)
  unfold separatorAnswers
  exact answers.comp catalogue

theorem separator_poly :
    ComputableInPolyTime (fun p : State × Domain => separator p.1 p.2) (encPair S D) O :=
  MatchingPivot.summarize_poly.comp separatorAnswers_poly

theorem separatorAttempt_poly : ComputableInPolyTime separatorAttempt S O :=
  findSome_poly (fst G T) separator_poly

theorem attempt_poly : ComputableInPolyTime attempt S O := by
  have keep := (optionSome B).comp (snd S B)
  have work := optionElimWithInput (body := fun (_ : State) bit => some bit)
    componentAttempt_poly separatorAttempt_poly keep
  exact work.of_enc_eq (fun s => by cases h : componentAttempt s <;> simp [attempt,h])

theorem follow_poly : ComputableInPolyTime follow S O := by
  have accept := (optionSome B).comp (bool_not.comp (snd S B))
  have work := optionElimWithInput (body := fun (_ : State) bit => some (!bit))
    attempt_poly MatchingPivot.follow_poly accept
  exact work.of_enc_eq (fun s => by cases h : attempt s <;> simp [follow,h])

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2) (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents
