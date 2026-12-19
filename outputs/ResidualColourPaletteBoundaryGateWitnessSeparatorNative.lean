import ResidualColourPaletteBoundaryGateWitnessSeparator
import ResidualColourPaletteBoundaryGateWitnessComponentsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Table Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev W := encPair H R
private abbrev Q := encPair B W
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Pin := encPair D L
private abbrev J := encPair Pin C
private abbrev Root := encPair D R
private abbrev A := encPair Root C
private abbrev G := encPair Root E
private abbrev Entry := encPair C O
private abbrev M := encList Entry
private abbrev EntrySet := encPair C M
private abbrev Ms := encList EntrySet
private abbrev P := encPair (encPair D Ms) L

theorem compatible_with_poly : ComputableInPolyTime compatibleWith (encPair Pin L) B := by
  let saved := fst Pin L
  let p := saved.snd'
  let l := snd Pin L
  let forward := Support.allowed_pair_poly.comp (saved.fst'.prod (p.prod l))
  let reverse := Support.allowed_pair_poly.comp (saved.fst'.prod (l.prod p))
  exact bool_and' forward reverse

theorem pinned_poly : ComputableInPolyTime pinned J C := by
  let job := encPair J R
  let check := compatible_with_poly.comp ((fst job L).fst'.fst'.prod (snd job L))
  have scan : ComputableInPolyTime (fun p : Condition × Clause Nat =>
      p.2.filter (fun l => compatibleWith (p.1.1,l))) job R :=
    filterWithInput (snd J R) check
  exact mapWithInput (f := fun (q : Condition) r => r.filter (fun l => compatibleWith (q.1,l)))
    (snd Pin C) scan

theorem remaining_poly : ComputableInPolyTime remaining (encPair H R) C := by
  let input := encPair H R
  let keep := bool_not.comp (beq (snd input R) (fst input R).snd')
  exact filterWithInput (fst H R).snd' keep

theorem sides_poly : ComputableInPolyTime sides (encPair H R) E := by
  have machine := WitnessSplit.components_poly.comp ((fst H R).fst'.prod remaining_poly)
  exact machine.of_enc_eq (fun _ => rfl)

theorem local_answer_poly : ComputableInPolyTime localAnswer H O := by
  let empty := contains (snd D C) (const ([] : Clause Nat))
  let accept := Witness.any_seed_poly.comp WitnessSplit.local_setup_poly
  let fail := const (encIn := H) (encOut := O) (some false)
  let pass := const (encIn := H) (encOut := O) (some true)
  let miss := const (encIn := H) (encOut := O) none
  exact (empty.ite fail (accept.ite pass miss)).of_enc_eq (fun _ => rfl)

theorem keys_poly : ComputableInPolyTime keys A E := by
  let q := fst A L
  let condition := (q.fst'.fst'.prod (snd A L)).prod q.snd'
  have rows := mapWithInput (f := fun (p : Side) l => pinned ((p.1.1,l),p.2))
    (fst Root C).snd' (pinned_poly.comp condition)
  exact (CanonicalResidual.AutarkyProfile.dedup_poly C).comp rows

theorem memo_poly : ComputableInPolyTime memo A M := by
  let q := fst A C
  let rows := snd A C
  have result := local_answer_poly.comp (q.fst'.fst'.prod rows)
  exact mapWithInput (f := fun (p : Side) g => (g,localAnswer (p.1.1,g))) keys_poly (rows.prod result)

theorem read_answer_poly : ComputableInPolyTime readAnswer (encPair M C) O := by
  let z := encPair M C
  let item := snd z Entry
  let wanted := (fst z Entry).snd'
  have hit := findWithInput (test := fun (p : Memo × CNF Nat) (e : CNF Nat × Option Bool) => e.1 == p.2)
    (fst M C) (beq item.fst' wanted)
  have reply := optionMapWithInput (f := fun (_ : Memo × CNF Nat) (e : CNF Nat × Option Bool) => e.2)
    hit item.snd'
  exact optionGetDWithInput reply (const none)

private theorem catalog_poly : ComputableInPolyTime catalog G Ms := by
  let r := snd G C
  let m := memo_poly.comp ((fst G C).fst'.prod r)
  exact mapWithInput (f := fun (q : Split) g => (g,memo (q.1,g))) (snd Root E) (r.prod m)

theorem meet_answers_poly : ComputableInPolyTime meetAnswers Os O := by
  let yes := const (encIn := Os) (encOut := O) (some true)
  let no := const (encIn := Os) (encOut := O) (some false)
  have allYes := allWithInput (test := fun (_ : List (Option Bool)) (r : Option Bool) => r == some true)
    (id' (encIn := Os)) (beq (snd Os O) (const (some true)))
  exact ((contains id' no).ite no (allYes.ite yes (const none))).of_enc_eq (fun _ => rfl)

theorem join_answers_poly : ComputableInPolyTime joinAnswers Os O := by
  let yes := const (encIn := Os) (encOut := O) (some true)
  let no := const (encIn := Os) (encOut := O) (some false)
  have allNo := allWithInput (test := fun (_ : List (Option Bool)) (r : Option Bool) => r == some false)
    (id' (encIn := Os)) (beq (snd Os O) (const (some false)))
  exact ((contains id' yes).ite yes (allNo.ite no (const none))).of_enc_eq (fun _ => rfl)

private theorem phase_answer_poly : ComputableInPolyTime phaseAnswer P O := by
  let head := fst P EntrySet
  let stored := snd P EntrySet
  let key := pinned_poly.comp ((head.fst'.fst'.prod head.snd').prod stored.fst')
  have scan := mapWithInput (f := fun (q : (Table × Catalog) × Literal Nat) e =>
    readAnswer (e.2,pinned ((q.1.1,q.2),e.1))) (fst (encPair D Ms) L).snd'
    (read_answer_poly.comp (stored.snd'.prod key))
  exact (meet_answers_poly.comp scan).of_enc_eq (fun _ => rfl)

theorem split_answer_poly : ComputableInPolyTime splitAnswer G O := by
  let job := encPair Root Ms
  let q := fst job L
  let trial := (q.fst'.fst'.prod q.snd').prod (snd job L)
  have answers := mapWithInput (f := fun (p : (Table × Clause Nat) × Catalog) l =>
    phaseAnswer ((p.1.1,p.2),l)) (fst Root Ms).snd' (phase_answer_poly.comp trial)
  have machine := (join_answers_poly.comp answers).comp ((fst Root E).prod catalog_poly)
  exact machine.of_enc_eq (fun _ => rfl)

private theorem maybe_split_poly :
    ComputableInPolyTime (fun q : Split => if 2 ≤ q.2.length then splitAnswer q else none) G O := by
  let separate := unary_le' (const 2) ((length_list C).comp (snd Root E))
  have choose := separate.ite split_answer_poly (const none)
  refine choose.of_enc_eq ?_
  intro q
  by_cases enough : 2 ≤ q.2.length <;> simp [enough]

private theorem test_poly : ComputableInPolyTime test (encPair H R) O := by
  have addSides : ComputableInPolyTime (fun q : Scope × Clause Nat => ((q.1.1,q.2),sides q))
      (encPair H R) G := ((fst H R).fst'.prod (snd H R)).prod sides_poly
  have machine := maybe_split_poly.comp addSides
  refine machine.of_enc_eq ?_
  intro q
  unfold test
  rfl

theorem sweep_poly : ComputableInPolyTime sweep H O :=
  findSome_poly (offer := fun (s : Scope) c => test (s,c)) (snd D C) test_poly

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B W).fst'
  let ready := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  let program := (fst B W).ite (const (some false)) (sweep_poly.comp ready)
  exact program.of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main WitnessSplit.run_bank_poly keep).of_enc_eq ?_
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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator
