import ResidualColourPairRigidContextClosure
import ResidualColourPairRigidAffineNative
import ResidualGuardedParityDelayedSyndromeTargetNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations encEqn encSystem)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

abbrev encChoice := encPair encSystem encSystem
abbrev encChoices := encList encChoice
abbrev encState := encPair encSystem encChoices

private abbrev X := encSystem
private abbrev Y := encEqn
private abbrev J := encChoice
private abbrev Js := encChoices
private abbrev S := encState
private abbrev V := encNames
private abbrev B := encBool
private abbrev L := encOption X
private abbrev R := encPair X J
private abbrev W := encPair J X
private abbrev P := encPair V S
private abbrev D := encOption B

set_option maxHeartbeats 1200000

private theorem entails_poly :
    ComputableInPolyTime (fun q : Equations × Equations => Parallels.entails q.1 q.2) J B :=
  allWithInput (test := fun (p : Equations × Equations) e => AffineWidthTwo.implies (p.1,e))
    (snd X X) (AffineWidthTwo.implies_poly.comp ((fst J Y).fst'.prod (snd J Y)))

theorem fuse_under_poly :
    ComputableInPolyTime (fun q : Equations × Choices => fuseUnder q.1 q.2) R L := by
  let base := fst X J
  let branches := snd X J
  let a := branches.fst'
  let b := branches.snd'
  let f := listAppend' base a
  let g := listAppend' base b
  let keepA := (optionSome X).comp a
  let keepB := (optionSome X).comp b
  let liveF := XORSAT.computableInPolyTime_solve.comp f
  let liveG := XORSAT.computableInPolyTime_solve.comp g
  let nested1 := entails_poly.comp (f.prod b)
  let nested2 := entails_poly.comp (g.prod a)
  let same := parallel_poly.comp (f.prod g)
  let joined := (optionSome X).comp (join_poly.comp (a.prod g))
  let emit := same.ite joined (const (encOut := L) none)
  exact (liveF.ite (liveG.ite (nested1.ite keepB (nested2.ite keepA emit)) keepA) keepB).of_enc_eq
    (fun _ => rfl)

theorem pool_poly : ComputableInPolyTime pool Js X := by
  let row := listAppend' (fst X X) (snd X X)
  exact ((flatten Y).comp (map row)).of_enc_eq (fun _ => by
    simp only [pool,Function.comp_apply,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl)

theorem names_poly : ComputableInPolyTime names Js V :=
  AffineRows.labels_poly.comp pool_poly

private theorem factors_poly : ComputableInPolyTime factors Js SignatureImage.encBody := by
  let alt := cons' (fst X X) (cons' (snd X X) (const (encOut := encList X) []))
  exact map ((const (encOut := V) []).prod alt)

theorem initializes_poly : ComputableInPolyTime initializes Js S := by
  let seed := Target.context_poly.comp ((const (encOut := X) []).prod factors_poly)
  let common := AffineRows.normalize_poly.comp (names_poly.prod seed)
  exact (common.prod id').of_enc_eq (fun _ => rfl)

attribute [local irreducible] fuseUnder in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Equations × Choices => offer p.1 p.2) R (encOption W) := by
  let reply := (fst R X).snd'.prod (snd R X)
  let run := optionMapWithInput (f := fun (q : Equations × Choices) H => (q.2,H)) fuse_under_poly reply
  exact run.of_enc_eq (fun _ => rfl)

attribute [local irreducible] offer in
theorem select_poly : ComputableInPolyTime select S (encOption W) := by
  let run := offer_poly.comp ((fst S J).fst'.prod (snd S J))
  exact (findSome_poly (offer := fun (s : State) q => offer s.1 q) (snd X Js) run).of_enc_eq (fun _ => rfl)

private theorem discard_poly :
    ComputableInPolyTime (fun q : ChoicesList × Choices => discard q.1 q.2) (encPair Js J) Js := by
  let arg := encPair Js J
  let test := bool_not.comp (beq (snd arg J) (fst arg J).snd')
  exact filterWithInput (test := fun (q : ChoicesList × Choices) f => f != q.2) (fst Js J) test

theorem step_poly :
    ComputableInPolyTime (fun p : List Nat × State => step p.1 p.2) P S := by
  let s := snd V S
  let picked := select_poly.comp s
  let args := fst P W
  let choice := snd P W
  let previous := args.snd'
  let rows := AffineRows.normalize_poly.comp (args.fst'.prod choice.snd')
  let emit := (listAppend' previous.fst' rows).prod
    (discard_poly.comp (previous.snd'.prod choice.fst'))
  exact (optionElimWithInput (body := fun p q =>
    (p.2.1 ++ AffineRows.normalize p.1 q.2,discard p.2.2 q.1)) picked s emit).of_enc_eq
    (fun p => by
      simp only [Function.comp_apply,step]
      cases select p.2 <;> rfl)

theorem close_poly : ComputableInPolyTime close Js S := by
  let count := length_list J
  let rows := (length_list Y).comp pool_poly
  have cards : PolyBounded (fun qs => (Js qs).length) (fun qs => (pool qs).length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using rows.polyBounded_length
  have width := ((PolyBounded.const 4).mul names_poly.polyBounded_length).add (PolyBounded.const 5)
  have bytes := ((PolyBounded.const 2).mul (((PolyBounded.const 2).mul cards).mul width)).add
    ((PolyBounded.const 1).add ((id' (encIn := Js)).polyBounded_length))
  let inv (qs : ChoicesList) (_ : Nat) (s : State) :=
    Scoped (names qs) s ∧ load s ≤ 2 * (pool qs).length ∧ List.Sublist s.2 qs
  refine (iterateWith_spec (step := step) names_poly count initializes_poly step_poly inv
    (fun qs => ⟨initializes_scoped qs,initializes_load qs,List.Sublist.refl _⟩)
    (fun qs _ s _ h => ⟨step_scoped h.1,(step_load (names qs) s).trans h.2.1,
      (step_subsets (names qs) s).trans h.2.2⟩) bytes ?_).1
  intro qs _ s _ h
  have size := AffineRows.board_size h.1.1
  have rows : s.1.length ≤ 2 * (pool qs).length := (Nat.le_add_right s.1.length (pool s.2).length).trans h.2.1
  have guard : (X s.1).length ≤ 2 * (pool qs).length * (4 * (V (names qs)).length + 5) :=
    size.trans (Nat.mul_le_mul_right (4 * (V (names qs)).length + 5) rows)
  have remaining : (Js s.2).length ≤ (Js qs).length := length_encList_sublist J h.2.2
  change (encPair X Js s).length ≤
    2 * (2 * (pool qs).length * (4 * (V (names qs)).length + 5)) + (1 + (Js qs).length)
  rw [length_encPair]
  omega

theorem decide_state_poly : ComputableInPolyTime decideState S D := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst X Js)
  let empty := (length_list_binary J).comp (snd X Js)
  let noPairs : ComputableInPolyTime (fun s : State => s.2.isEmpty) S B :=
    (beq empty (const 0)).of_enc_eq (fun ⟨_,xs⟩ => by cases xs <;> rfl)
  exact live.ite (noPairs.ite (const (encOut := D) (some true)) (const (encOut := D) none))
    (const (encOut := D) (some false))

theorem solve_board_poly : ComputableInPolyTime solveBoard Js D := decide_state_poly.comp close_poly

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual
