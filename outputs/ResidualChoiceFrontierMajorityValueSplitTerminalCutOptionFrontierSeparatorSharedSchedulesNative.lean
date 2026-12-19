import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorSharedSchedules

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules

open SignedSharing (Form Triple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev F := SignedSharing.encForm
private abbrev T := SignedSharing.encTriple
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev P := encList (encPair W B)
private abbrev J := encPair K F
private abbrev H := encPair K P
private abbrev C := encList H
private abbrev G := encOption encCNF
private abbrev O := encOption B
private abbrev A := encPair U D
private abbrev X := encPair U (encPair Q K)
private abbrev Y := encPair A encCNF
private abbrev R := encPair U (encPair E (encPair C J))
private abbrev S := encPair U (encPair E (encPair encCNF (encList J)))
private abbrev V := encPair U (encPair E (encPair C (encList J)))
private abbrev ReportInput := Nat × (Ports.Ends × (Table × Job))
private abbrev ReportsInput := Nat × (Ports.Ends × (CNF Nat × List Job))
private abbrev Ready := Nat × (Ports.Ends × (Table × List Job))
private abbrev Input := Nat × (Query × List Nat)

attribute [local irreducible] jobs fits requested keys plans lookup report reports expand run compile solve
  PatternGuard.run GroundContext.formReport GroundRows.rowFormula Shared.layout boundaryNames

theorem jobs_poly : ComputableInPolyTime jobs D (encList J) := by
  let d := fst D F
  let f := snd D F
  have ns := Binary.scope_poly.comp (d.snd'.fst'.prod f)
  exact (mapWithInput (f := fun (d : Shared.Layout) f => (LocalScope.scope d.2.1 f,f))
    GuardedContext.wideBodies_poly (ns.prod f)).of_enc_eq (fun _ => by unfold jobs; rfl)

theorem fits_poly : ComputableInPolyTime fits K B :=
  (unary_le' (length_list N) (const 3)).of_enc_eq (fun _ => by unfold fits; rfl)

theorem keys_poly : ComputableInPolyTime keys (encList J) (encList K) := by
  have requestedPoly := (filter fits_poly).comp (map (fst K F))
  exact ((AutarkyProfile.dedup_poly K).comp requestedPoly).of_enc_eq
    (fun _ => by unfold keys requested; rfl)

theorem plans_poly : ComputableInPolyTime (fun p : CNF Nat × List (List Nat) => plans p.1 p.2)
    (encPair encCNF (encList K)) C := by
  let z := encPair encCNF (encList K)
  let ns := snd z K
  let base := (fst z K).fst'
  have plan := (PatternGuard.schedule_poly 3).comp (base.prod ns)
  exact (mapWithInput (f := fun (p : CNF Nat × List (List Nat)) ns => (ns,PatternGuard.schedule 3 p.1 ns))
    (snd encCNF (encList K)) (ns.prod plan)).of_enc_eq (fun _ => by unfold plans; rfl)

theorem lookup_poly : ComputableInPolyTime (fun p : Table × List Nat => lookup p.1 p.2)
    (encPair C K) (encOption P) := by
  let z := encPair C K
  have same := beq (snd z H).fst' (fst z H).snd'
  have first := findWithInput (test := fun (p : Table × List Nat) row => row.1 == p.2) (fst C K) same
  exact (optionMapWithInput (f := fun (_ : Table × List Nat) entry => entry.2) first (snd z H).snd').of_enc_eq
    (fun _ => by unfold lookup; rfl)

theorem report_poly : ComputableInPolyTime
    (fun p : ReportInput => report p.1 p.2.1 p.2.2.1 p.2.2.2) R G := by
  let v := snd U (encPair E (encPair C J))
  let ns := v.snd'.snd'.fst'
  have fit := fits_poly.comp ns
  have lookupPlan := lookup_poly.comp (v.snd'.fst'.prod ns)
  let record := fst R P
  let data := record.snd'
  let body := data.snd'.snd'.snd'.prod data.fst'
  have call := PatternGuard.run_poly.comp ((record.fst'.prod (body.prod data.snd'.snd'.fst')).prod (snd R P))
  have execution := optionElimWithInput (body := fun (p : ReportInput) plan =>
    PatternGuard.run p.1 (p.2.2.2.2,p.2.1) p.2.2.2.1 plan) lookupPlan (const none) call
  exact (fit.ite execution (const none)).of_enc_eq (fun p => by
    simp only [report,Function.comp_apply]
    cases lookup p.2.2.1 p.2.2.2.1 <;> rfl)

theorem reports_poly : ComputableInPolyTime
    (fun p : ReportsInput => reports p.1 p.2.1 p.2.2.1 p.2.2.2) S (encList G) := by
  let data := snd U (encPair E (encPair encCNF (encList J)))
  let all := data.snd'.snd'
  have table := plans_poly.comp (data.snd'.fst'.prod (keys_poly.comp all))
  have prep := (fst U (encPair E (encPair encCNF (encList J)))).prod (data.fst'.prod (table.prod all))
  let v := fst V J
  let entry := snd V J
  have args := v.fst'.prod (v.snd'.fst'.prod (v.snd'.snd'.fst'.prod entry))
  have call := mapWithInput (f := fun (p : Ready) job => report p.1 p.2.1 p.2.2.1 job)
    (snd U (encPair E (encPair C (encList J)))).snd'.snd' (report_poly.comp args)
  exact (call.comp prep).of_enc_eq (fun _ => by unfold reports; rfl)

theorem expand_poly : ComputableInPolyTime
    (fun p : (Nat × Shared.Layout) × CNF Nat => expand p.1.1 p.1.2 p.2) Y G := by
  let param := fst A encCNF
  let d := param.snd'
  let base := snd A encCNF
  let raw := (fst Y T).fst'.snd'.fst'
  let ground := (optionSome encCNF).comp (GroundRows.rowFormula_poly.comp (raw.prod (snd Y T)))
  have around := mapWithInput (f := fun (p : (Nat × Shared.Layout) × CNF Nat) t =>
    some (GroundRows.rowFormula p.1.2.1 t)) d.snd'.snd'.fst' ground
  have bodies := reports_poly.comp (param.fst'.prod (d.fst'.prod (base.prod (jobs_poly.comp d))))
  have full := cons' ((optionSome encCNF).comp base) (listAppend' around bodies)
  exact (Binary.assemble_poly.comp (d.fst'.prod full)).of_enc_eq
    (fun _ => by unfold expand GroundContext.formReport; rfl)

theorem run_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => run p.1 p.2) A G := by
  exact (optionElimWithInput (body := fun (p : Nat × Shared.Layout) base => expand p.1 p.2 base)
    GuardedContext.seed_poly (const none) expand_poly).of_enc_eq (fun p => by
      unfold run
      cases GuardedContext.seed p.1 p.2 <;> rfl)

theorem compile_poly : ComputableInPolyTime (fun p : Input => compile p.1 p.2.1 p.2.2) X G := by
  let p := snd U (encPair Q K)
  have layout := Shared.layout_poly.comp (p.fst'.prod (boundaryNames_poly.comp p))
  exact (run_poly.comp ((fst U (encPair Q K)).prod layout)).of_enc_eq (fun _ => by unfold compile; rfl)

theorem solve_poly : ComputableInPolyTime (fun p : Input => solve p.1 p.2.1 p.2.2) X O := by
  exact (optionElimWithInput (body := fun (_ : Input) f => GroundContext.answer f)
    compile_poly (const none) (GroundContext.answer_poly.comp (snd X encCNF))).of_enc_eq (fun p => by
      unfold solve
      cases compile p.1 p.2.1 p.2.2 <;> rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules
