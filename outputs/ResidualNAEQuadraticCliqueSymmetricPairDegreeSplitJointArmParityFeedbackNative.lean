import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParityFeedbackRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table Pins equations equations_poly)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime rawBooleanDecide

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev OB := encOption B
private abbrev T := encList (encPair N (encPair N B))
private abbrev R := encPair K (encPair OB OB)
private abbrev Rs := encList R
private abbrev Pin := encPair K B
private abbrev Ps := encList Pin
private abbrev S := encSum B E
private abbrev P := encPair E K
private abbrev F := encPair P B
private abbrev G := encPair E Rs

theorem parity_projection_poly :
    ComputableInPolyTime (fun p : (Energy×Key)×Bool=>parityProjection p.1.1 p.1.2 p.2) F E := by
  let env := fst P B
  let p := env.snd'
  let b := snd P B
  let pin := p.snd'.prod (p.fst'.prod b)
  let table := cons' pin (const (encOut:=T) [])
  exact Budget.transport_poly.comp (table.prod env.fst')

attribute [local irreducible] parityProjection

theorem parity_report_poly :
    ComputableInPolyTime (fun p : Energy×Key=>parityReport p.1 p.2) P R := by
  let left := raw_boolean_decide_poly.comp (parity_projection_poly.comp (id'.prod (const (encOut:=B) false)))
  let right := raw_boolean_decide_poly.comp (parity_projection_poly.comp (id'.prod (const (encOut:=B) true)))
  exact (snd E K).prod (left.prod right)

attribute [local irreducible] parityReport

theorem parity_reports_poly : ComputableInPolyTime parityReports E Rs :=
  mapWithInput (f:=fun (e : Energy) p=>parityReport e p)
    (Recover.PairBoundary.candidates_poly.comp (snd I Ws)) parity_report_poly

theorem parity_report_sat_poly : ComputableInPolyTime parityReportSat R B := by
  let answers := snd K (encPair OB OB)
  exact bool_or' (beq answers.fst' (const (some true))) (beq answers.snd' (const (some true)))

theorem parity_report_reject_poly : ComputableInPolyTime parityReportReject R B := by
  let answers := snd K (encPair OB OB)
  exact bool_and' (beq answers.fst' (const (some false))) (beq answers.snd' (const (some false)))

theorem parity_report_pins_poly : ComputableInPolyTime parityReportPins R Ps := by
  let key := fst K (encPair OB OB)
  let answers := snd K (encPair OB OB)
  let failLeft := beq answers.fst' (const (some false))
  let failRight := beq answers.snd' (const (some false))
  let left := cons' (key.prod (const (encOut:=B) true)) (const [])
  let right := cons' (key.prod (const (encOut:=B) false)) (const [])
  exact failLeft.ite left (failRight.ite right (const []))

attribute [local irreducible] parityReportSat parityReportReject parityReportPins

private theorem parity_batch_reports_poly :
    ComputableInPolyTime (fun p : Energy×List ParityReport=>
      if p.2.any parityReportSat then Sum.inl true
      else if p.2.any parityReportReject then Sum.inl false
      else
        let ps := p.2.flatMap parityReportPins
        if ps.isEmpty then Sum.inr p.1
        else if XORSAT.solve (equations ps) then Sum.inr (Budget.contract p.1 ps)
        else Sum.inl false) G S := by
  let e := fst E Rs
  let rs := snd E Rs
  let sat := anyWithInput (test:=fun (_ : Energy×List ParityReport) r=>parityReportSat r)
    rs (parity_report_sat_poly.comp (snd G R))
  let reject := anyWithInput (test:=fun (_ : Energy×List ParityReport) r=>parityReportReject r)
    rs (parity_report_reject_poly.comp (snd G R))
  let ps := flatMapWithInput (f:=fun (_ : Energy×List ParityReport) r=>parityReportPins r)
    rs (parity_report_pins_poly.comp (snd G R))
  let empty := (listIsEmpty' Pin).comp ps
  let consistent := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp ps)
  let next := (sumInr B E).comp (Budget.contract_poly.comp (e.prod ps))
  let idle := (sumInr B E).comp e
  let accepted := const (encIn:=G) (encOut:=S) (Sum.inl true)
  let rejected := const (encIn:=G) (encOut:=S) (Sum.inl false)
  exact sat.ite accepted (reject.ite rejected (empty.ite idle (consistent.ite next rejected)))

theorem parity_feedback_batch_poly : ComputableInPolyTime parityFeedbackBatch E S :=
  parity_batch_reports_poly.comp (id'.prod parity_reports_poly)

attribute [local irreducible] parityFeedbackBatch

theorem parity_feedback_step_poly : ComputableInPolyTime parityFeedbackStep S S := by
  let done := sumInl B E
  let resume := optionElimWithInput (body:=fun (_ : Energy) b=>Sum.inl b)
    raw_boolean_decide_poly parity_feedback_batch_poly (done.comp (snd E B))
  exact (sumElim done resume).of_enc_eq (fun p=>by cases p <;> rfl)

private theorem parity_feedback_size_poly :
    PolyBounded (fun e : Energy=>(E e).length) (fun e=>Budget.cap (E e).length+2) :=
  Budget.cap_poly.add (.const 2)

theorem parity_feedback_state_encoded_bound (e : Energy) (k : Nat) :
    (S (parityFeedbackStep^[k] (Sum.inr e))).length≤Budget.cap (E e).length+2 := by
  cases h : parityFeedbackStep^[k] (Sum.inr e) with
  | inl b => simp [encBool_apply]
  | inr r =>
    obtain ⟨mass,count,names⟩ := parity_feedback_iterate_resources e k h
    have bound := Budget.storage_bound mass count names
    rw [encOption_some,List.length_cons] at bound
    change (E r).length+1≤Budget.cap (E e).length at bound
    rw [encSum_inr,List.length_cons]
    omega

theorem parity_feedback_run_poly : ComputableInPolyTime parityFeedbackRun E S :=
  iterate Alternating.rounds_poly (sumInr B E) parity_feedback_step_poly
    parity_feedback_size_poly (fun e i _=>parity_feedback_state_encoded_bound e i)

theorem parity_feedback_solve_poly : ComputableInPolyTime parityFeedbackSolve E OB :=
  ((sumElim (optionSome B) (const (encIn:=E) (encOut:=OB) none)).comp parity_feedback_run_poly).of_enc_eq
    (fun e=>by unfold parityFeedbackSolve; simp only [Function.comp_apply]; cases parityFeedbackRun e <;> rfl)

#print axioms parity_projection_poly
#print axioms parity_reports_poly
#print axioms parity_feedback_batch_poly
#print axioms parity_feedback_state_encoded_bound
#print axioms parity_feedback_solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
