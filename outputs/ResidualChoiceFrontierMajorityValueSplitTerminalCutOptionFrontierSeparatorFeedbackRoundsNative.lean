import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorFeedbackRounds

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScheduleFeedback (observeAt learn recover)
open SharedSchedules (jobs)

set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev F := SignedSharing.encForm
private abbrev T := SignedSharing.encTriple
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev P := ObservationCache.encPlan
private abbrev L := ObservationCache.encEntry
private abbrev H := encPair K P
private abbrev TB := encList H
private abbrev J := encPair K F
private abbrev JS := encList J
private abbrev Z := encPair K ObservationCache.encObserved
private abbrev M := encList Z
private abbrev LitRow := encList (encPair N B)
private abbrev S := encPair encCNF (encPair TB B)
private abbrev G := encOption encCNF
private abbrev O := encOption B
private abbrev A := encPair U D
private abbrev X := encPair U (encPair Q K)
private abbrev Y := encPair U (encPair E (encPair TB J))
private abbrev V := encPair U (encPair E (encPair encCNF JS))
private abbrev C := encPair (encPair U (encPair E TB)) JS
private abbrev Prepared := Bank × State
private abbrev CV := encPair M S
private abbrev W := encPair A (encPair encCNF JS)
private abbrev CallInput := Nat × (Ports.Ends × (SharedSchedules.Table × SharedSchedules.Job))
private abbrev PrepareInput := Nat × (Ports.Ends × (CNF Nat × List SharedSchedules.Job))
private abbrev Request := (Nat × Shared.Layout) × (CNF Nat × List SharedSchedules.Job)
private abbrev Input := Nat × (Query × List Nat)

attribute [local irreducible] capture view hints catalogBank advance prepareRounds budget iterate finish withJobs run
  compile solve SharedSchedules.jobs SharedSchedules.lookup SharedSchedules.plans SharedSchedules.keys
  SharedSchedules.fits ScheduleRefresh.refreshTable Shared.layout boundaryNames learn recover BinaryCoreSummary.catalog

theorem capture_poly : ComputableInPolyTime (fun p : CallInput => capture p.1 p.2.1 p.2.2.1 p.2.2.2) Y Z := by
  let data := snd U (encPair E (encPair TB J))
  let ns := data.snd'.snd'.fst'
  have findPlan := SharedSchedules.lookup_poly.comp (data.snd'.fst'.prod ns)
  have pl := (optionGetD P).comp (findPlan.prod (const []))
  let current := fst Y L
  let d := current.snd'
  let task := current.fst'.prod ((d.snd'.snd'.snd'.prod d.fst').prod d.snd'.snd'.fst')
  have ask := ScheduleFeedback.observeAt_poly.comp (task.prod (snd Y L))
  have obs := mapWithInput (f := fun (p : CallInput) e =>
    observeAt p.1 (p.2.2.2.2,p.2.1) p.2.2.2.1 e) pl ask
  exact (ns.prod obs).of_enc_eq (fun _ => by unfold capture; rfl)

theorem view_poly : ComputableInPolyTime (fun p : SharedSchedules.Table × Entry => view p.1 p.2)
    (encPair TB Z) ObservationCache.encObserved := by
  let e := snd TB Z
  have found := SharedSchedules.lookup_poly.comp ((fst TB Z).prod e.fst')
  have pl := (optionGetD P).comp (found.prod (const []))
  exact (ObservationCache.overlay_poly.comp (e.snd'.prod pl)).of_enc_eq (fun _ => by unfold view; rfl)

theorem hints_poly : ComputableInPolyTime (fun p : Bank × SharedSchedules.Table => hints p.1 p.2)
    (encPair M TB) encCNF := by
  let d := fst (encPair M TB) Z
  let e := snd (encPair M TB) Z
  have table := view_poly.comp (d.snd'.prod e)
  have learnOne := ScheduleFeedback.learn_poly.comp (e.fst'.prod table)
  exact (flatMapWithInput (encB := LitRow)
    (f := fun (p : Bank × SharedSchedules.Table) (e : Entry) => learn e.1 (view p.2 e))
    (fst M TB) learnOne).of_enc_eq (fun _ => by unfold hints; rfl)

theorem catalogBank_poly : ComputableInPolyTime catalogBank M encCNF := by
  have forEntry := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (snd M Z).fst'
  exact (flatMapWithInput (encB := LitRow)
    (f := fun (_ : Bank) (e : Entry) => BinaryCoreSummary.catalog e.1) (id' (encIn := M)) forEntry).of_enc_eq
    (fun _ => by unfold catalogBank; rfl)

theorem advance_poly : ComputableInPolyTime (fun p : Bank × State => advance p.1 p.2) (encPair M S) S := by
  let s := snd M S
  have facts := hints_poly.comp ((fst M S).prod s.snd'.fst')
  have more := listAppend' s.fst' facts
  let q := encPair S encCNF
  let next := snd S encCNF
  let saved := fst q TB
  let table := snd q TB
  have refreshed := ScheduleRefresh.refreshTable_poly.comp (next.prod (fst S encCNF).snd'.fst')
  have update := (saved.snd'.prod (table.prod (beq table saved.fst'.snd'.fst'))).comp (id'.prod refreshed)
  exact (s.snd'.snd'.ite s (update.comp (s.prod more))).of_enc_eq (fun _ => by unfold advance; rfl)

private theorem plan_size (base : CNF Nat) (ns : List Nat) (old : SharedSchedules.Plan) :
    (P (ScheduleRefresh.refresh base ns old)).length = (P old).length := by
  unfold ScheduleRefresh.refresh
  induction old with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons,ObservationCache.encEntry,encList_cons,List.length_append,
      length_frame,length_encPair,encBool_apply,List.length_cons,List.length_nil] at ih ⊢
    rw [ih]

theorem table_size (base : CNF Nat) (old : SharedSchedules.Table) :
    (TB (ScheduleRefresh.refreshTable base old)).length = (TB old).length := by
  unfold ScheduleRefresh.refreshTable
  induction old with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons,encList_cons,List.length_append,length_frame,length_encPair,plan_size,ih]

theorem advance_size (bank : Bank) (s : State) :
    (S (advance bank s)).length ≤ (S s).length + 2 * (encCNF (catalogBank bank)).length := by
  unfold advance
  split
  · omega
  · let extra := hints bank s.2.1
    have trimmed : (encCNF extra).length ≤ (encCNF (catalogBank bank)).length :=
      length_encList_sublist (encList (encPair N B)) (hints_sublist ..)
    have appendBound : (encCNF (s.1 ++ extra)).length ≤ (encCNF s.1).length + (encCNF extra).length := by
      simp only [encCNF,encList_append,List.length_append]
      omega
    change (S (s.1 ++ extra,ScheduleRefresh.refreshTable (s.1 ++ extra) s.2.1,_)).length ≤ _
    simp only [length_encPair,table_size,encBool_apply,List.length_cons,List.length_nil]
    omega

theorem prepareRounds_poly : ComputableInPolyTime
    (fun p : PrepareInput => prepareRounds p.1 p.2.1 p.2.2.1 p.2.2.2) V CV := by
  let d := snd U (encPair E (encPair encCNF JS))
  let todo := d.snd'.snd'
  have table := SharedSchedules.plans_poly.comp (d.snd'.fst'.prod (SharedSchedules.keys_poly.comp todo))
  let origin := fst V TB
  let saved := snd V TB
  let x := origin.snd'
  have viewIn := (origin.fst'.prod (x.fst'.prod saved)).prod x.snd'.snd'
  let captured := fst C J
  have params := captured.fst'.fst'.prod (captured.fst'.snd'.fst'.prod (captured.fst'.snd'.snd'.prod (snd C J)))
  have collect := mapWithInput (f := fun (p : (Nat × (Ports.Ends × SharedSchedules.Table)) × List SharedSchedules.Job) j =>
    capture p.1.1 p.1.2.1 p.1.2.2 j) (snd (encPair U (encPair E TB)) JS) (capture_poly.comp params)
  have initial := x.snd'.fst'.prod (saved.prod (const (encOut := B) false))
  exact (((collect.comp viewIn).prod initial).comp (id'.prod table)).of_enc_eq (fun _ => by
    unfold prepareRounds
    rfl)

theorem iterate_poly : ComputableInPolyTime (fun p : List SharedSchedules.Job × Prepared => iterate p.1 p.2)
    (encPair JS CV) S := by
  let bank := (snd JS CV).fst'
  let start := (snd JS CV).snd'
  have count := unary_add' (unary_mul' (const 8)
    ((length_list K).comp (SharedSchedules.keys_poly.comp (fst JS CV)))) (const 1)
  have size := (PolyBounded.const 2).mul ((catalogBank_poly.comp bank).polyBounded_length)
  have loop := iterateWith_of_bounded_growth (step := advance) bank count start advance_poly size
    (fun p s => advance_size p.2.1 s)
  exact loop.of_enc_eq (fun _ => by unfold iterate budget; rfl)

theorem finish_poly : ComputableInPolyTime (fun p : Shared.Layout × Prepared => finish p.1 p.2.1 p.2.2)
    (encPair D CV) G := by
  let pack := encPair D CV
  let d := fst D CV
  let p := snd D CV
  let t := fst pack T
  let row := snd pack T
  have groundOne := (optionSome encCNF).comp (GroundRows.rowFormula_poly.comp (t.fst'.fst'.prod row))
  have ground := mapWithInput (f := fun (p : Shared.Layout × Prepared) t =>
    some (GroundRows.rowFormula p.1.1 t)) d.snd'.snd'.fst' groundOne
  let c := fst pack Z
  let e := snd pack Z
  have obs := view_poly.comp (c.snd'.snd'.snd'.fst'.prod e)
  have one := ScheduleFeedback.recover_poly.comp (e.fst'.prod obs)
  have reports := mapWithInput (f := fun (p : Shared.Layout × Prepared) (e : Entry) =>
    recover e.1 (view p.2.2.2.1 e)) p.fst' one
  have full := cons' ((optionSome encCNF).comp p.snd'.fst') (listAppend' ground reports)
  exact (Binary.assemble_poly.comp (d.fst'.prod full)).of_enc_eq
    (fun _ => by unfold finish GroundContext.formReport; rfl)

theorem withJobs_poly : ComputableInPolyTime
    (fun p : Request => withJobs p.1.1 p.1.2 p.2.1 p.2.2) W G := by
  let todo := (snd A (encPair encCNF JS)).snd'
  let d := (fst A (encPair encCNF JS)).snd'
  have safe := allWithInput (test := fun (_ : Request) (j : SharedSchedules.Job) => SharedSchedules.fits j.1) todo
    (SharedSchedules.fits_poly.comp (snd W J).fst')
  have args := (fst A (encPair encCNF JS)).fst'.prod (d.fst'.prod (snd A (encPair encCNF JS)))
  have ready := prepareRounds_poly.comp args
  let original := fst W CV
  let prepared := snd W CV
  have state := iterate_poly.comp (original.snd'.snd'.prod prepared)
  have emission := finish_poly.comp (original.fst'.snd'.prod (prepared.fst'.prod state))
  exact (safe.ite (emission.comp (id'.prod ready)) (const none)).of_enc_eq (fun _ => by unfold withJobs; rfl)

theorem run_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => run p.1 p.2) A G := by
  let p := fst A encCNF
  let base := snd A encCNF
  have applyJobs := withJobs_poly.comp (p.prod (base.prod (SharedSchedules.jobs_poly.comp p.snd')))
  exact (optionElimWithInput (body := fun (p : Nat × Shared.Layout) base =>
    withJobs p.1 p.2 base (jobs p.2)) GuardedContext.seed_poly (const none) applyJobs).of_enc_eq (fun p => by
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

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds
