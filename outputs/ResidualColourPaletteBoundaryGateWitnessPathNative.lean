import ResidualColourPaletteBoundaryGateWitnessPathEntry
import ResidualColourPaletteBoundaryGateWitnessPairLearningNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Scope Table Setup)
open WitnessPairSeparator (Pins)

set_option maxRecDepth 6500
set_option maxHeartbeats 1650000

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev O := encOption B
private abbrev Pair := encPair L L
private abbrev Es := encList Pair
private abbrev K := encPair C Es
private abbrev Trial := encPair K Pair
private abbrev RoleCode := encPair (encPair D R) R
private abbrev FrameCode := encPair (encPair D R) E
private abbrev PhaseCode := encPair (encPair D E) L
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem alphabet_poly : ComputableInPolyTime WitnessBinary.alphabet C R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)

theorem initial_poly : ComputableInPolyTime initial H Es := by
  let active := alphabet_poly.comp (snd D C)
  exact (WitnessPairLearning.edges_poly.comp ((fst D C).prod (active.prod active))).of_enc_eq (fun _ => rfl)

private theorem bridges_poly : ComputableInPolyTime (fun q : (Edges × Pins) × Literal Nat => bridges q.1 q.2)
    (encPair (encPair Es Pair) L) B := by
  let read := fst (encPair Es Pair) L
  let p := snd (encPair Es Pair) L
  exact bool_and' (contains read.fst' (read.snd'.fst'.prod p))
    (contains read.fst' (read.snd'.snd'.prod p))

private theorem survives_poly : ComputableInPolyTime survives Trial B := by
  let row := encPair Trial R
  let lift := (fst row L).fst'.fst'.snd'.prod (fst row L).fst'.snd'
  have inside := anyWithInput (test := fun (q : (State × Pins) × Clause Nat) p =>
    bridges (q.1.1.2,q.1.2) p) (snd Trial R) (bridges_poly.comp (lift.prod (snd row L)))
  have machine := allWithInput (test := fun (q : State × Pins) r =>
    r.any (bridges (q.1.2,q.2))) (fst K Pair).fst' inside
  exact machine.of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime (fun q : State => step q.1 q.2) K Es :=
  filterWithInput (test := fun (q : State) p => survives (q,p)) (snd C Es) survives_poly

theorem close_poly : ComputableInPolyTime close K Es := by
  let fuel := (length_list Pair).comp (snd C Es)
  have machine := (iterateWith_spec (fst C Es) fuel (snd C Es) step_poly
    (fun (q : State) _ es => (Es es).length ≤ (Es q.2).length)
    (fun _ => le_rfl)
    (fun q _ es _ bound => (length_encList_sublist Pair (step_sublist q.1 es)).trans bound)
    (snd C Es).polyBounded_length (fun _ _ _ _ h => h)).1
  exact machine.of_enc_eq (fun _ => rfl)

private theorem killed_poly : ComputableInPolyTime killed K B := by
  let row := encPair K R
  let ctx := (fst row L).fst'.snd'
  let l := snd row L
  have active := anyWithInput (test := fun (q : State × Clause Nat) p => q.1.2.contains (p,p))
    (snd K R) (contains ctx (l.prod l))
  have emptyRow :
      ComputableInPolyTime (fun q : State × Clause Nat => !(q.2.any fun p => q.1.2.contains (p,p)))
        row B := bool_not.comp active
  exact anyWithInput (test := fun (q : State) r => !(r.any fun p => q.2.contains (p,p)))
    (fst C Es) emptyRow

private theorem report_poly : ComputableInPolyTime report K O := by
  let small := unary_le' ((length_list R).comp (fst C Es)) (const 3)
  let decision := small.ite (const (encOut := O) (some true)) (const none)
  have machine := killed_poly.ite (const (some false)) decision
  refine machine.of_enc_eq ?_
  intro q
  by_cases h : killed q = true <;> by_cases k : q.1.length ≤ 3 <;> simp [report,h,k]

theorem basic_poly : ComputableInPolyTime basic H O := by
  let rs := snd D C
  let prep := rs.prod (close_poly.comp (rs.prod initial_poly))
  exact (report_poly.comp prep).of_enc_eq (fun _ => rfl)

private theorem viable_poly : ComputableInPolyTime WitnessSplit.viable (encPair D R) R := by
  let q := fst (encPair D R) L
  let l := snd (encPair D R) L
  exact filterWithInput (test := fun (p : Table × Clause Nat) l => Support.allowedPair p.1 l l)
    (snd D R) (Support.allowed_pair_poly.comp (q.fst'.prod (l.prod l)))

private theorem role_poly : ComputableInPolyTime role FrameCode RoleCode := by
  let head := fst (encPair D R) E
  let rows := snd (encPair D R) E
  let out := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp ((flatten L).comp (flatten R))
  exact ((head.fst'.prod (viable_poly.comp head)).prod (out.comp rows)).of_enc_eq (fun _ => rfl)

theorem choices_poly : ComputableInPolyTime choices FrameCode R :=
  WitnessQuotient.representatives_poly.comp role_poly

attribute [local irreducible] basic WitnessSeparator.pinned

theorem phase_poly : ComputableInPolyTime phase PhaseCode O := by
  let args := fst PhaseCode C
  let g := snd PhaseCode C
  let table := args.fst'.fst'
  let restricted := WitnessSeparator.pinned_poly.comp ((table.prod args.snd').prod g)
  have replies := mapWithInput (f := fun (q : Phase) g => basic (q.1.1,WitnessSeparator.pinned ((q.1.1,q.2),g)))
    (fst (encPair D E) L).snd' (basic_poly.comp (table.prod restricted))
  have machine := WitnessSeparator.meet_answers_poly.comp replies
  refine machine.of_enc_eq ?_
  intro q
  unfold phase
  rfl

attribute [local irreducible] phase

theorem answer_poly : ComputableInPolyTime answer FrameCode O := by
  let args := fst FrameCode L
  let p := snd FrameCode L
  let scan := phase_poly.comp ((args.fst'.fst'.prod args.snd').prod p)
  have replies := mapWithInput (f := fun (q : Frame) p => phase ((q.1.1,q.2),p)) choices_poly scan
  have machine := WitnessSeparator.join_answers_poly.comp replies
  refine machine.of_enc_eq ?_
  intro q
  unfold answer
  rfl

attribute [local irreducible] answer WitnessSeparator.sides

private theorem test_poly : ComputableInPolyTime test (encPair H R) O := by
  let labels := (fst H R).fst'.prod (snd H R)
  have machine := answer_poly.comp (labels.prod WitnessSeparator.sides_poly)
  refine machine.of_enc_eq ?_
  intro q
  unfold test
  rfl

private theorem pivot_poly : ComputableInPolyTime pivot H O := by
  have pick := findWithInput (test := fun (_ : Scope) (_ : Clause Nat) => true) (snd D C) (const true)
  have machine := optionElimWithInput (body := fun (s : Scope) (r : Clause Nat) => test (s,r))
    pick (const (encOut := O) (some true)) test_poly
  refine machine.of_enc_eq ?_
  intro s
  unfold pivot
  rfl

private theorem orElse_poly {α : Type} {enc : α ↪ List Bool} {a b : α → Option Bool}
    (first : ComputableInPolyTime a enc O) (later : ComputableInPolyTime b enc O) :
    ComputableInPolyTime (fun q => (a q).orElse fun _ => b q) enc O := by
  refine (optionElimWithInput (body := fun (_ : α) b => some b) first later
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro q
  cases a q <;> rfl

theorem solve_poly : ComputableInPolyTime solve H O :=
  (orElse_poly basic_poly pivot_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] solve WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H O := by
  let table := (fst H C).fst'
  let rows := snd H C
  have replies := mapWithInput (f := fun (s : Scope) g => solve (s.1,g))
    WitnessSplit.components_poly (solve_poly.comp (table.prod rows))
  refine (WitnessSeparator.meet_answers_poly.comp replies).of_enc_eq ?_
  intro s
  unfold direct
  rfl

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (direct_poly.comp staged)
  refine machine.of_enc_eq ?_
  intro q
  unfold attempt
  rfl

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  exact (orElse_poly main WitnessPairLearning.run_bank_poly).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath
