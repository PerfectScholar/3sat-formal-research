import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorScheduleFeedback

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2000000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev W := encList B
private abbrev J := encPair N B
private abbrev R := encList J
private abbrev O := encOption B
private abbrev C := encOption encCNF
private abbrev F := SignedSharing.encForm
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev L := encPair W B
private abbrev P := encPair W (encPair B O)
private abbrev H := encList P
private abbrev S := encPair K H
private abbrev G := encPair U (encPair Q K)
private abbrev I := encPair U (encPair Q (encPair encCNF K))
private abbrev V := encPair S R
private abbrev Input := Nat × (Query × (CNF Nat × List Nat))
private abbrev BitInput := (List Nat × List Bool) × Nat
private abbrev Clause := Cslib.Logic.PL.Clause Nat
private abbrev ClauseInput := Clause × (List Nat × List Bool)
private abbrev ClauseTest := (List Nat × List Observation) × Clause

attribute [local irreducible] observeAt observe possible bit learn recover strengthen step
  PatternGuard.probe PatternGuard.schedule Binary.summarize

theorem observeAt_poly : ComputableInPolyTime
    (fun p : (Nat × (Query × List Nat)) × (List Bool × Bool) => observeAt p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair G L) P := by
  let entry := snd G L
  exact (entry.fst'.prod (entry.snd'.prod PatternGuard.probe_poly.snd')).of_enc_eq
    (fun _ => by unfold observeAt; rfl)

theorem observe_poly (width : Nat) : ComputableInPolyTime
    (fun p : Input => observe width p.1 p.2.1 p.2.2.1 p.2.2.2) I H := by
  let data := snd U (encPair Q (encPair encCNF K))
  have tags := (PatternGuard.schedule_poly width).comp data.snd'
  let inItem := fst I L
  let payload := inItem.snd'
  let job := inItem.fst'.prod (payload.fst'.prod payload.snd'.snd')
  have mapped := mapWithInput (f := fun (p : Input) entry => observeAt p.1 p.2.1 p.2.2.2 entry)
    tags (observeAt_poly.comp (job.prod (snd I L)))
  exact mapped.of_enc_eq (fun _ => by unfold observe; rfl)

theorem possible_poly : ComputableInPolyTime possible P B := by
  let pass := snd W (encPair B O)
  have rejects := beq pass.snd' (const (encOut := O) (some false))
  exact (bool_and' pass.fst' (bool_not.comp rejects)).of_enc_eq (fun _ => by unfold possible; rfl)

theorem bit_poly : ComputableInPolyTime (fun p : BitInput => bit p.1.1 p.1.2 p.2)
    (encPair (encPair K W) N) B := by
  let M := encPair (encPair K W) N
  let val := snd M J
  let matchName := beq val.fst' (fst M J).snd'
  have field := findWithInput (test := fun (p : BitInput) a => a.1 == p.2)
    ((zip N B).comp (fst (encPair K W) N)) matchName
  have boolField := optionMapWithInput (f := fun (_ : BitInput) a => a.2) field val.snd'
  exact ((optionGetD B).comp (boolField.prod (const false))).of_enc_eq (fun _ => by unfold bit; rfl)

theorem clause_poly : ComputableInPolyTime (fun p : ClauseInput => Cslib.Logic.PL.Clause.eval (bit p.2.1 p.2.2) p.1)
    (encPair R (encPair K W)) B := by
  let M := encPair R (encPair K W)
  let fields := (fst M J).snd'
  let literal := snd M J
  have same := beq (bit_poly.comp (fields.prod literal.fst')) literal.snd'
  exact (anyWithInput (test := fun (p : ClauseInput) l => bit p.2.1 p.2.2 l.1 == l.2)
    (fst R (encPair K W)) same).of_enc_eq (fun _ => rfl)

theorem learn_poly : ComputableInPolyTime (fun p : List Nat × List Observation => learn p.1 p.2) S encCNF := by
  let input := fst V P
  let e := snd V P
  have skip := bool_not.comp (possible_poly.comp e)
  have holds := clause_poly.comp (input.snd'.prod (input.fst'.fst'.prod e.fst'))
  have test := allWithInput (test := fun (p : ClauseTest) e =>
    !possible e || Cslib.Logic.PL.Clause.eval (bit p.1.1 e.1) p.2) (fst S R).snd' (bool_or' skip holds)
  have catalog := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (fst K H)
  exact (filterWithInput (test := fun (p : List Nat × List Observation) r =>
    p.2.all (fun e => !possible e || Cslib.Logic.PL.Clause.eval (bit p.1 e.1) r)) catalog test).of_enc_eq
    (fun _ => by unfold learn; rfl)

theorem recover_poly : ComputableInPolyTime (fun p : List Nat × List Observation => recover p.1 p.2) S C := by
  let job := (fst W (encPair B O)).prod (snd W (encPair B O)).snd'
  have report := (map job).comp (snd K H)
  exact (Binary.summarize_poly.comp ((fst K H).prod report)).of_enc_eq (fun _ => by unfold recover; rfl)

theorem strengthen_poly : ComputableInPolyTime
    (fun p : CNF Nat × (List Nat × List Observation) => strengthen p.1 p.2.1 p.2.2)
    (encPair encCNF S) encCNF := by
  exact (listAppend' (fst encCNF S) (learn_poly.comp (snd encCNF S))).of_enc_eq
    (fun _ => by unfold strengthen; rfl)

theorem step_poly (width : Nat) : ComputableInPolyTime
    (fun p : Input => step width p.1 p.2.1 p.2.2.1 p.2.2.2) I (encPair encCNF C) := by
  have prep := (id' (encIn := I)).prod (observe_poly width)
  let cfg := (fst I H).snd'.snd'
  let data := cfg.snd'.prod (snd I H)
  let next := strengthen_poly.comp (cfg.fst'.prod data)
  let same := recover_poly.comp data
  exact ((next.prod same).comp prep).of_enc_eq (fun _ => by unfold step; rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback
