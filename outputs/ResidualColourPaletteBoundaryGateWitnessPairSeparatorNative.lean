import ResidualColourPaletteBoundaryGateWitnessPairSeparator
import ResidualColourPaletteBoundaryGateWitnessSeparatorNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Scope Table Setup)
open WitnessSeparator (compatibleWith localAnswer readAnswer)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev D := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Pair := encPair L L
private abbrev Root := encPair R R
private abbrev LabelsCode := encPair D Root
private abbrev FrameCode := encPair LabelsCode E
private abbrev CutCode := encPair H Root
private abbrev SideCode := encPair LabelsCode C
private abbrev M := encList (encPair C O)
private abbrev Entry := encPair C M
private abbrev Ms := encList Entry
private abbrev PhaseCode := encPair (encPair D Ms) Pair

private theorem tail_rows_poly : ComputableInPolyTime tailRows CutCode C := by
  let source := fst H Root
  let roots := snd H Root
  let dropLeft := WitnessSeparator.remaining_poly.comp (source.prod roots.fst')
  have program := WitnessSeparator.remaining_poly.comp ((source.fst'.prod dropLeft).prod roots.snd')
  exact program.of_enc_eq (fun _ => rfl)

theorem sides_poly : ComputableInPolyTime sides CutCode E := by
  have program := WitnessSplit.components_poly.comp ((fst H Root).fst'.prod tail_rows_poly)
  exact program.of_enc_eq (fun _ => rfl)

theorem intersect_rows_poly : ComputableInPolyTime intersectRows (encPair C C) C := by
  let job := encPair R R
  have row : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.filter p.2.contains) job R :=
    filterWithInput (fst R R) (contains (fst job L).snd' (snd job L))
  exact (ComputableInPolyTime.map row).comp (ComputableInPolyTime.zip R R)

private theorem pair_pinned_poly :
    ComputableInPolyTime pairPinned (encPair (encPair D Pair) C) C := by
  let pins := fst (encPair D Pair) C
  let rows := snd (encPair D Pair) C
  let start := WitnessSeparator.pinned_poly.comp ((pins.fst'.prod pins.snd'.fst').prod rows)
  exact (WitnessSeparator.pinned_poly.comp ((pins.fst'.prod pins.snd'.snd').prod start)).of_enc_eq (fun _ => rfl)

theorem keys_poly : ComputableInPolyTime keys SideCode E := by
  let q := fst LabelsCode C
  let body := snd LabelsCode C
  let left := WitnessSeparator.keys_poly.comp ((q.fst'.prod q.snd'.fst').prod body)
  let right := WitnessSeparator.keys_poly.comp ((q.fst'.prod q.snd'.snd').prod body)
  let job := encPair E E
  let pair := encPair job C
  have row := mapWithInput (f := fun (p : (List (CNF Nat) × List (CNF Nat)) × CNF Nat) b =>
    intersectRows (p.2,b)) (fst job C).snd'
    (intersect_rows_poly.comp ((fst pair C).snd'.prod (snd pair C)))
  have product := flatMapWithInput
    (f := fun (p : List (CNF Nat) × List (CNF Nat)) a => p.2.map (fun b => intersectRows (a,b)))
    (fst E E) row
  have finish := (CanonicalResidual.AutarkyProfile.dedup_poly C).comp product
  exact (finish.comp (left.prod right)).of_enc_eq (fun _ => rfl)

theorem memo_poly : ComputableInPolyTime memo SideCode M := by
  let key := snd SideCode C
  let reply := WitnessSeparator.local_answer_poly.comp ((fst SideCode C).fst'.fst'.prod key)
  exact mapWithInput (f := fun (q : Side) g => (g,localAnswer (q.1.1,g))) keys_poly (key.prod reply)

private theorem catalog_poly : ComputableInPolyTime catalog FrameCode Ms := by
  let block := snd FrameCode C
  let fill := memo_poly.comp ((fst FrameCode C).fst'.prod block)
  exact mapWithInput (f := fun (q : Frame) g => (g,memo (q.1,g))) (snd LabelsCode E) (block.prod fill)

private theorem phase_poly : ComputableInPolyTime phase PhaseCode O := by
  let phaseArgs := fst PhaseCode Entry
  let stored := snd PhaseCode Entry
  let mask := pair_pinned_poly.comp ((phaseArgs.fst'.fst'.prod phaseArgs.snd').prod stored.fst')
  have scan := mapWithInput (f := fun (q : (Table × WitnessSeparator.Catalog) × Pins) e =>
    readAnswer (e.2,pairPinned ((q.1.1,q.2),e.1))) (fst (encPair D Ms) Pair).snd'
    (WitnessSeparator.read_answer_poly.comp (stored.snd'.prod mask))
  exact (WitnessSeparator.meet_answers_poly.comp scan).of_enc_eq (fun _ => rfl)

theorem admissible_poly : ComputableInPolyTime admissible LabelsCode (encList Pair) := by
  let job := encPair LabelsCode L
  let x := fst job L
  let y := snd job L
  let ok := WitnessSeparator.compatible_with_poly.comp ((x.fst'.fst'.prod x.snd').prod y)
  have keep := filterWithInput
    (test := fun (p : Labels × Literal Nat) l => compatibleWith ((p.1.1,p.2),l))
    (fst LabelsCode L).snd'.snd' ok
  have row := mapWithInput (f := fun (p : Labels × Literal Nat) l => (p.2,l))
    keep (x.snd'.prod y)
  exact flatMapWithInput (f := fun (p : Labels) l =>
    (p.2.2.filter fun r => compatibleWith ((p.1,l),r)).map (l, ·))
    (snd D Root).fst' row

theorem answer_poly : ComputableInPolyTime answer FrameCode O := by
  let job := encPair LabelsCode Ms
  let q := fst job Pair
  let pin := snd job Pair
  let test := phase_poly.comp ((q.fst'.fst'.prod q.snd').prod pin)
  have replies := mapWithInput (f := fun (p : Labels × WitnessSeparator.Catalog) v =>
    phase ((p.1.1,p.2),v)) (admissible_poly.comp (fst LabelsCode Ms)) test
  have machine := (WitnessSeparator.join_answers_poly.comp replies).comp ((fst LabelsCode E).prod catalog_poly)
  exact machine.of_enc_eq (fun _ => rfl)

private theorem with_sides_poly :
    ComputableInPolyTime (fun q : Frame => if 2 ≤ q.2.length then answer q else none) FrameCode O := by
  let enough := unary_le' (const 2) ((length_list C).comp (snd LabelsCode E))
  have machine := enough.ite answer_poly (const none)
  refine machine.of_enc_eq ?_
  intro q
  by_cases pass : 2 ≤ q.2.length <;> simp [pass]

attribute [local irreducible] sides answer

private theorem test_poly : ComputableInPolyTime test CutCode O := by
  let roots := snd H Root
  let ready := ((fst H Root).fst'.prod roots).prod sides_poly
  have machine := with_sides_poly.comp ready
  refine machine.of_enc_eq ?_
  intro q
  unfold test withSides
  rfl

private theorem second_poly : ComputableInPolyTime second (encPair H R) O := by
  let job := encPair (encPair H R) R
  let q := fst (encPair H R) R
  let r := snd (encPair H R) R
  have tryBoth : ComputableInPolyTime (fun p : (Scope × Clause Nat) × Clause Nat =>
    test (p.1.1,(p.1.2,p.2))) job O := test_poly.comp (q.fst'.prod (q.snd'.prod r))
  have machine := findSome_poly (offer := fun (s : Scope × Clause Nat) c => test (s.1,(s.2,c)))
    WitnessSeparator.remaining_poly tryBoth
  refine machine.of_enc_eq ?_
  intro p
  unfold second
  rfl

theorem sweep_poly : ComputableInPolyTime sweep H O := by
  have machine := findSome_poly (offer := fun (s : Scope) c => second (s,c)) (snd D C) second_poly
  exact machine.of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let ready := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (sweep_poly.comp ready)
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main WitnessSeparator.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator
