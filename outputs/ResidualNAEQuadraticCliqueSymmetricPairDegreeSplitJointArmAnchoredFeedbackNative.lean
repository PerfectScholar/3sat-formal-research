import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAnchoredFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table Pins)
set_option maxHeartbeats 4000000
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
private abbrev Pin := encPair K B
private abbrev Ps := encList Pin
private abbrev S := encSum B E
private abbrev AC := encPair K (encPair B B)
private abbrev ACs := encList AC
private abbrev AR := encPair AC OB
private abbrev ARs := encList AR
private abbrev L := encPair N B
private abbrev Cl := encList L
private abbrev C := encList Cl
private abbrev EN := encPair E N
private abbrev Q := encPair EN AC
private abbrev G := encPair E ARs
private abbrev H := encPair G C

theorem anchor_root_poly : ComputableInPolyTime anchorRoot E N :=
  (headD (encA:=N) 0).comp (live_poly.comp (snd I Ws))

attribute [local irreducible] anchorRoot

theorem anchor_cases_poly : ComputableInPolyTime anchorCases E ACs := by
  let p := snd E K
  let root := anchor_root_poly.comp (fst E K)
  let away := bool_and' (bne p.fst' root) (bne p.snd' root)
  let chosen := filterWithInput (test:=fun (e : Energy) p=>p.1!=anchorRoot e && p.2!=anchorRoot e)
    (Recover.PairBoundary.candidates_poly.comp (snd I Ws)) away
  let value (b c : Bool) := p.prod (const (encOut:=encPair B B) (b,c))
  let four := cons' (value false false) (cons' (value false true)
    (cons' (value true false) (cons' (value true true) (const []))))
  exact flatMapWithInput (f:=fun (_ : Energy) p=>[(p,false,false),(p,false,true),(p,true,false),(p,true,true)]) chosen four

theorem anchor_projection_poly :
    ComputableInPolyTime (fun p : (Energy×Nat)×AnchorCase=>anchorProjection p.1.1 p.1.2 p.2) Q E := by
  let env := fst EN AC
  let q := snd EN AC
  let first := q.fst'.fst'.prod (env.snd'.prod q.snd'.fst')
  let second := q.fst'.snd'.prod (env.snd'.prod q.snd'.snd')
  let table := cons' first (cons' second (const (encOut:=T) []))
  exact Budget.transport_poly.comp (table.prod env.fst')

attribute [local irreducible] anchorProjection

theorem anchor_reports_poly : ComputableInPolyTime anchorReports E ARs := by
  let e := fst E AC
  let q := snd E AC
  let projection := anchor_projection_poly.comp ((e.prod (anchor_root_poly.comp e)).prod q)
  let report := q.prod (raw_boolean_decide_poly.comp projection)
  exact mapWithInput (f:=fun (e : Energy) q=>(q,rawBooleanDecide (anchorProjection e (anchorRoot e) q))) anchor_cases_poly report

attribute [local irreducible] anchorReports

theorem anchor_clause_poly : ComputableInPolyTime anchorClause AC Cl := by
  let q := id' (encIn:=AC)
  let first := q.fst'.fst'.prod (bool_not.comp q.snd'.fst')
  let second := q.fst'.snd'.prod (bool_not.comp q.snd'.snd')
  exact cons' first (cons' second (const []))

attribute [local irreducible] anchorClause

theorem anchor_formula_poly :
    ComputableInPolyTime (fun p : Energy×List AnchorReport=>anchorFormula p.1 p.2) G C := by
  let e := fst E ARs
  let rs := snd E ARs
  let r := snd G AR
  let rejected := filterWithInput (test:=fun (_ : Energy×List AnchorReport) r=>r.2==some false)
    rs (beq r.snd' (const (some false)))
  have emit : ComputableInPolyTime (fun x : (Energy×List AnchorReport)×AnchorReport=>anchorClause x.2.1)
      (encPair G AR) Cl := anchor_clause_poly.comp r.fst'
  let mapped := mapWithInput (f:=fun (_ : Energy×List AnchorReport) r=>anchorClause r.1)
    rejected emit
  let root := cons' ((anchor_root_poly.comp e).prod (const (encOut:=B) false)) (const (encOut:=Cl) [])
  exact cons' root mapped

attribute [local irreducible] anchorFormula

theorem anchor_parity_clauses_poly :
    ComputableInPolyTime (fun p : Key×Bool=>anchorParityClauses p.1 p.2) (encPair K B) C := by
  let p := fst K B
  let clause (b c : Bool) := cons' (p.fst'.prod (const (encOut:=B) b))
    (cons' (p.snd'.prod (const (encOut:=B) c)) (const (encOut:=Cl) []))
  let yes := cons' (clause true true) (cons' (clause false false) (const (encOut:=C) []))
  let no := cons' (clause false true) (cons' (clause true false) (const (encOut:=C) []))
  exact (snd K B).ite yes no

attribute [local irreducible] anchorParityClauses

theorem anchor_pin_offer_poly :
    ComputableInPolyTime (fun p : CNF Nat×Key=>anchorPinOffer p.1 p.2) (encPair C K) Ps := by
  let f := fst C K
  let p := snd C K
  let rejects (b : Bool) := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (listAppend' f (anchor_parity_clauses_poly.comp (p.prod (const (encOut:=B) b)))))
  let pin (b : Bool) := cons' (p.prod (const (encOut:=B) b)) (const (encOut:=Ps) [])
  refine ((rejects false).ite (pin true) ((rejects true).ite (pin false) (const []))).of_enc_eq ?_
  intro x
  unfold anchorPinOffer
  cases h : TwoSAT.solve (x.1++anchorParityClauses x.2 false) <;>
    cases k : TwoSAT.solve (x.1++anchorParityClauses x.2 true) <;> simp [Function.comp_apply,h,k]

attribute [local irreducible] anchorPinOffer

theorem anchor_pins_poly :
    ComputableInPolyTime (fun p : Energy×CNF Nat=>anchorPins p.1 p.2) (encPair E C) Ps := by
  let X := encPair E C
  let cs := Recover.PairBoundary.candidates_poly.comp ((fst E C).snd')
  let offer := anchor_pin_offer_poly.comp (((fst X K).snd').prod (snd X K))
  exact flatMapWithInput (f:=fun (x : Energy×CNF Nat) p=>anchorPinOffer x.2 p) cs offer

attribute [local irreducible] anchorPins

theorem anchor_witness_check_poly :
    ComputableInPolyTime (fun p : Energy×CNF Nat=>anchorWitnessCheck p.1 p.2) (encPair E C) B := by
  let X := encPair E C
  let data := fst X W
  let row := snd X W
  let x := TwoSAT.computableInPolyTime_assignment.comp (data.snd'.prod row.fst'.fst')
  let y := TwoSAT.computableInPolyTime_assignment.comp (data.snd'.prod row.fst'.snd')
  let score := (beq x y).ite row.snd' (intBin_neg.comp row.snd')
  let emitted := mapWithInput (f:=fun (p : Energy×CNF Nat) (r : Coupling)=>
    intSpin (TwoSAT.assignment p.2 r.1.1 == TwoSAT.assignment p.2 r.1.2) r.2)
    (fst E C).snd' score
  exact intBin_le' (intBin_sum.comp emitted) (fst E C).fst'

attribute [local irreducible] anchorWitnessCheck

private theorem anchor_batch_data_poly :
    ComputableInPolyTime (fun p : (Energy×List AnchorReport)×CNF Nat=>
      if p.1.2.any (fun r=>r.2==some true) then Sum.inl true
      else if !TwoSAT.solve p.2 then Sum.inl false
      else if anchorWitnessCheck p.1.1 p.2 then Sum.inl true
      else
        let ps := anchorPins p.1.1 p.2
        if ps.isEmpty then Sum.inr p.1.1 else Sum.inr (Budget.contract p.1.1 ps)) H S := by
  let e := (fst G C).fst'
  let rs := (fst G C).snd'
  let f := snd G C
  let sat := anyWithInput (test:=fun (_ : (Energy×List AnchorReport)×CNF Nat) r=>r.2==some true)
    rs (beq (snd H AR).snd' (const (some true)))
  let reject := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp f)
  let witness := anchor_witness_check_poly.comp (e.prod f)
  let ps := anchor_pins_poly.comp (e.prod f)
  let empty := (listIsEmpty' Pin).comp ps
  let next := (sumInr B E).comp (Budget.contract_poly.comp (e.prod ps))
  let idle := (sumInr B E).comp e
  let accepted := const (encIn:=H) (encOut:=S) (Sum.inl true)
  let rejected := const (encIn:=H) (encOut:=S) (Sum.inl false)
  exact sat.ite accepted (reject.ite rejected (witness.ite accepted (empty.ite idle next)))

theorem anchor_feedback_batch_poly : ComputableInPolyTime anchorFeedbackBatch E S :=
  anchor_batch_data_poly.comp ((id'.prod anchor_formula_poly).comp (id'.prod anchor_reports_poly))

#print axioms anchor_cases_poly
#print axioms anchor_reports_poly
#print axioms anchor_pins_poly
#print axioms anchor_feedback_batch_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

