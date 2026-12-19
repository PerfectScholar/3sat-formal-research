import ResidualColourPaletteBoundaryGateWitnessBinarySeparator
import ResidualColourPaletteBoundaryGateWitnessQuotientNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Scope Table Setup)
open WitnessPairSeparator (Cut Frame Labels Pins Side)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev D := GuardImplicationTable.encRows
private abbrev A := encPair D R
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev O := encOption B
private abbrev Pair := encPair L L
private abbrev Roots := encPair R R
private abbrev LabelsCode := encPair D Roots
private abbrev FrameCode := encPair LabelsCode E
private abbrev CutCode := encPair H Roots
private abbrev SideCode := encPair LabelsCode C
private abbrev M := encList (encPair C O)
private abbrev Entry := encPair C M
private abbrev Ms := encList Entry
private abbrev PhaseCode := encPair (encPair D Ms) Pair
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem name_poly : ComputableInPolyTime name L N := by
  let doubled := binary_mul.comp ((const (2 : Nat)).prod (fst N B))
  have digit : ComputableInPolyTime (fun p : Literal Nat => if p.2 then 1 else 0) L N := by
    refine ((snd N B).ite (const (encOut := N) 1) (const 0)).of_enc_eq ?_
    rintro ⟨v,b⟩
    cases b <;> rfl
  exact (binary_add' doubled digit).of_enc_eq (fun _ => rfl)

private theorem offer_poly : ComputableInPolyTime offer L L := name_poly.prod (const true)

private theorem forbid_poly : ComputableInPolyTime forbid Pair R := by
  let negative : ComputableInPolyTime (fun p : Literal Nat => (name p,false)) L L :=
    name_poly.prod (const false)
  let row := cons' (negative.comp (fst L L))
    (cons' (negative.comp (snd L L)) (const ([] : Clause Nat)))
  exact row.of_enc_eq (fun _ => rfl)

private theorem blocked_poly : ComputableInPolyTime blocked (encPair A L) C := by
  let job := encPair (encPair A L) L
  let p := (fst (encPair A L) L).snd'
  let q := snd (encPair A L) L
  have present : ComputableInPolyTime
      (fun z : ((Table × Clause Nat) × Literal Nat) × Literal Nat =>
        !Support.allowedPair z.1.1.1 z.1.2 z.2) job B := by
    let board := (fst (encPair A L) L).fst'.fst'
    exact bool_not.comp (Support.allowed_pair_poly.comp (board.prod (p.prod q)))
  have keeps := filterWithInput
    (test := fun (z : (Table × Clause Nat) × Literal Nat) p => !Support.allowedPair z.1.1 z.2 p)
    (fst A L).snd' present
  exact mapWithInput (f := fun (z : (Table × Clause Nat) × Literal Nat) p => forbid (z.2,p))
    keeps (forbid_poly.comp (p.prod q))

theorem formula_poly : ComputableInPolyTime formula H C := by
  let positive := (ComputableInPolyTime.map (ComputableInPolyTime.map offer_poly)).comp (snd D C)
  let unique := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)
  have negative : ComputableInPolyTime constraints A C :=
    flatMapWithInput (f := fun (q : Table × Clause Nat) p => blocked (q,p)) (snd D R) blocked_poly
  have machine := listAppend' positive (negative.comp ((fst D C).prod (unique.comp (snd D C))))
  exact machine.of_enc_eq (fun _ => rfl)

private theorem fits_poly : ComputableInPolyTime fits C B := by
  let fit := unary_le' (length_list L) (const 2)
  refine (allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2))
    (id' : ComputableInPolyTime id C C) (fit.comp (snd C R))).of_enc_eq ?_
  intro f
  rfl

theorem decide_local_poly : ComputableInPolyTime decideLocal H O := by
  let conflict := GuardImplicationTable.build_poly.comp formula_poly
  let respond := (optionSome B).comp (bool_not.comp conflict.fst')
  have machine := (fits_poly.comp (snd D C)).ite respond WitnessSeparator.local_answer_poly
  refine machine.of_enc_eq ?_
  intro s
  by_cases h : fits s.2 = true <;> simp [decideLocal,h]

private theorem memo_poly : ComputableInPolyTime memo SideCode M := by
  let key := snd SideCode C
  let reply := decide_local_poly.comp ((fst SideCode C).fst'.fst'.prod key)
  exact mapWithInput (f := fun (q : Side) g => (g,decideLocal (q.1.1,g)))
    WitnessPairSeparator.keys_poly (key.prod reply)

private theorem catalog_poly : ComputableInPolyTime catalog FrameCode Ms := by
  let block := snd FrameCode C
  let fill := memo_poly.comp ((fst FrameCode C).fst'.prod block)
  exact mapWithInput (f := fun (q : Frame) g => (g,memo (q.1,g))) (snd LabelsCode E) (block.prod fill)

private theorem phase_poly : ComputableInPolyTime WitnessPairSeparator.phase PhaseCode O := by
  let phaseArgs := fst PhaseCode Entry
  let stored := snd PhaseCode Entry
  let left := WitnessSeparator.pinned_poly.comp
    ((phaseArgs.fst'.fst'.prod phaseArgs.snd'.fst').prod stored.fst')
  let mask := WitnessSeparator.pinned_poly.comp
    ((phaseArgs.fst'.fst'.prod phaseArgs.snd'.snd').prod left)
  have scan := mapWithInput (f := fun (q : (Table × WitnessSeparator.Catalog) × Pins) e =>
    WitnessSeparator.readAnswer (e.2,WitnessPairSeparator.pairPinned ((q.1.1,q.2),e.1)))
    (fst (encPair D Ms) Pair).snd' (WitnessSeparator.read_answer_poly.comp (stored.snd'.prod mask))
  exact (WitnessSeparator.meet_answers_poly.comp scan).of_enc_eq (fun _ => rfl)

private theorem answer_reduced_poly : ComputableInPolyTime answerReduced FrameCode O := by
  let q := fst (encPair LabelsCode Ms) Pair
  let pin := snd (encPair LabelsCode Ms) Pair
  let test := phase_poly.comp ((q.fst'.fst'.prod q.snd').prod pin)
  have replies := mapWithInput (f := fun (p : Labels × WitnessSeparator.Catalog) v =>
    WitnessPairSeparator.phase ((p.1.1,p.2),v)) (WitnessPairSeparator.admissible_poly.comp (fst LabelsCode Ms)) test
  have machine := (WitnessSeparator.join_answers_poly.comp replies).comp ((fst LabelsCode E).prod catalog_poly)
  exact machine.of_enc_eq (fun _ => rfl)

theorem answer_poly : ComputableInPolyTime answer FrameCode O := by
  have machine := answer_reduced_poly.comp WitnessQuotient.reduced_poly
  refine machine.of_enc_eq ?_
  intro q
  unfold answer
  rfl

private theorem conditioned_poly :
    ComputableInPolyTime (fun q : Frame => if 2 ≤ q.2.length then answer q else none) FrameCode O := by
  let enough := unary_le' (const 2) ((length_list C).comp (snd LabelsCode E))
  have machine := enough.ite answer_poly (const none)
  refine machine.of_enc_eq ?_
  intro q
  by_cases h : 2 ≤ q.2.length <;> simp [h]

attribute [local irreducible] WitnessPairSeparator.sides answer

private theorem test_poly : ComputableInPolyTime test CutCode O := by
  let labels := (fst H Roots).fst'.prod (snd H Roots)
  have machine := conditioned_poly.comp (labels.prod WitnessPairSeparator.sides_poly)
  refine machine.of_enc_eq ?_
  intro q
  unfold test withSides
  rfl

private theorem second_poly : ComputableInPolyTime second (encPair H R) O := by
  let q := fst (encPair H R) R
  let r := snd (encPair H R) R
  let offer := test_poly.comp (q.fst'.prod (q.snd'.prod r))
  have machine := findSome_poly (offer := fun (s : Scope × Clause Nat) c => test (s.1,(s.2,c)))
    WitnessSeparator.remaining_poly offer
  exact machine.of_enc_eq (fun _ => rfl)

private theorem sweep_poly : ComputableInPolyTime sweep H O := by
  have machine := findSome_poly (offer := fun (s : Scope) c => second (s,c)) (snd D C) second_poly
  exact machine.of_enc_eq (fun _ => rfl)

theorem direct_poly : ComputableInPolyTime direct H O := by
  let table := (fst H C).fst'
  let rows := snd H C
  have phases := mapWithInput (f := fun (s : Scope) g => decideLocal (s.1,g))
    WitnessSplit.components_poly (decide_local_poly.comp (table.prod rows))
  exact (WitnessSeparator.meet_answers_poly.comp phases).of_enc_eq (fun _ => rfl)

private theorem orElse_poly {α : Type} {enc : α ↪ List Bool} {main fallback : α → Option Bool}
    (x : ComputableInPolyTime main enc O) (y : ComputableInPolyTime fallback enc O) :
    ComputableInPolyTime (fun q => (main q).orElse fun _ => fallback q) enc O := by
  let keep := (optionSome B).comp (snd enc B)
  refine (optionElimWithInput (body := fun (_ : α) b => some b) x y keep).of_enc_eq ?_
  intro q
  cases main q <;> rfl

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) ((orElse_poly direct_poly sweep_poly).comp staged)
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  exact (orElse_poly main WitnessQuotient.run_bank_poly).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary
