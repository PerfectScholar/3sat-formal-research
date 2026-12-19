import ResidualColourPaletteBoundaryGateWitnessQuotient
import ResidualColourPaletteBoundaryGateWitnessPairSeparatorNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Bank Scope Table)
open WitnessPairSeparator (Cut Frame)
open WitnessSeparator (compatibleWith)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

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
private abbrev Root := encPair R R
private abbrev LabelsCode := encPair D Root
private abbrev FrameCode := encPair LabelsCode E
private abbrev CutCode := encPair H Root
private abbrev RoleCode := encPair (encPair D R) R
private abbrev ProfileCode := encPair (encPair D R) L
private abbrev Entry := encPair R L
private abbrev EntryBank := encList Entry
private abbrev Keys := encList R

private theorem profile_poly : ComputableInPolyTime profile ProfileCode R := by
  let ctx := fst ProfileCode L
  let p := snd ProfileCode L
  let check := WitnessSeparator.compatible_with_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod p)
  exact filterWithInput (fst (encPair D R) L).snd' check

theorem table_poly : ComputableInPolyTime table RoleCode EntryBank := by
  let q := fst RoleCode L
  let p := snd RoleCode L
  let key := profile_poly.comp ((q.fst'.fst'.prod q.snd').prod p)
  exact mapWithInput (f := fun (q : Role) p => (profile ((q.1.1,q.2),p),p))
    (fst (encPair D R) R).snd' (key.prod p)

private theorem signatures_poly : ComputableInPolyTime signatures EntryBank Keys :=
  (CanonicalResidual.AutarkyProfile.dedup_poly R).comp (ComputableInPolyTime.map (fst R L))

private theorem first_for_poly : ComputableInPolyTime firstFor (encPair EntryBank R) (encOption L) := by
  let job := encPair EntryBank R
  let sig := (fst job Entry).snd'
  let entry := snd job Entry
  have hit := findWithInput (test := fun (p : ProfileBank × Clause Nat) (e : Clause Nat × Literal Nat) => e.1 == p.2)
    (fst EntryBank R) (beq entry.fst' sig)
  exact optionMapWithInput (f := fun (_ : ProfileBank × Clause Nat) (e : Clause Nat × Literal Nat) => e.2)
    hit entry.snd'

theorem representatives_poly : ComputableInPolyTime representatives RoleCode R := by
  have singleton : ComputableInPolyTime (Option.toList (α := Literal Nat)) (encOption L) R :=
    (optionElimWithInput (body := fun (_ : Option (Literal Nat)) l => [l])
      (id' (encIn := encOption L)) (const []) (cons' (snd (encOption L) L) (const []))).of_enc_eq
      (fun a => by cases a <;> rfl)
  have scan := flatMapWithInput (f := fun (t : ProfileBank) s => (firstFor (t,s)).toList)
    signatures_poly (singleton.comp first_for_poly)
  have eq (t : ProfileBank) (ks : List (Clause Nat)) :
      ks.filterMap (fun sig => firstFor (t,sig)) = ks.flatMap (fun sig => (firstFor (t,sig)).toList) := by
    induction ks with
    | nil => rfl
    | cons h rest ih =>
      cases result : firstFor (t,h) <;>
        simp only [List.filterMap_cons,result,List.flatMap_cons,Option.toList,List.nil_append,List.singleton_append,ih]
  have machine := scan.comp table_poly
  exact machine.of_enc_eq (fun q => congrArg R (eq (table q) (signatures (table q))))

private theorem exterior_poly : ComputableInPolyTime exterior E R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp ((flatten L).comp (flatten R))

theorem reduced_poly : ComputableInPolyTime reduced FrameCode FrameCode := by
  let prepared := encPair FrameCode R
  let saved := fst FrameCode R
  let left := saved.fst'.snd'.fst'
  let right := saved.fst'.snd'.snd'
  let table := saved.fst'.fst'
  let outer := snd FrameCode R
  let start := (id' (encIn := FrameCode)).prod (exterior_poly.comp (snd LabelsCode E))
  let c := representatives_poly.comp ((table.prod left).prod (listAppend' right outer))
  let d := representatives_poly.comp ((table.prod right).prod (listAppend' left outer))
  have combine : ComputableInPolyTime (fun p : Frame × Clause Nat =>
      ((p.1.1.1,(representatives ((p.1.1.1,p.1.1.2.1),p.1.1.2.2 ++ p.2),
        representatives ((p.1.1.1,p.1.1.2.2),p.1.1.2.1 ++ p.2))),p.1.2)) prepared FrameCode :=
    (table.prod (c.prod d)).prod saved.snd'
  exact (combine.comp start).of_enc_eq (fun _ => rfl)

theorem answer_poly : ComputableInPolyTime answer FrameCode O := by
  have machine := WitnessPairSeparator.answer_poly.comp reduced_poly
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
  let labels := (fst H Root).fst'.prod (snd H Root)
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
  refine machine.of_enc_eq ?_
  intro p
  unfold second
  rfl

theorem sweep_poly : ComputableInPolyTime sweep H O := by
  have machine := findSome_poly (offer := fun (s : Scope) c => second (s,c)) (snd D C) second_poly
  exact machine.of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (sweep_poly.comp staged)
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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient
