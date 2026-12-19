import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParityFeedbackNative
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins Table equations pins_hold expand lookup)
set_option maxHeartbeats 3500000

abbrev AnchorCase := Key×(Bool×Bool)
abbrev AnchorReport := AnchorCase×Option Bool

def anchorRoot (e : Energy) : Nat := (liveNames e.2).headD 0

def anchorRelative (root : Nat) (a : Nat→Bool) (v : Nat) : Bool := a root ^^ a v

def anchorTable (root : Nat) (q : AnchorCase) : Table :=
  [(q.1.1,(root,q.2.1)),(q.1.2,(root,q.2.2))]

def anchorProjection (e : Energy) (root : Nat) (q : AnchorCase) : Energy :=
  Budget.transport (anchorTable root q) e

def anchorCaseValid (root : Nat) (q : AnchorCase) : Prop :=
  q.1.1≠q.1.2 ∧ root≠q.1.1 ∧ root≠q.1.2

private theorem anchor_expand_first (root : Nat) (q : AnchorCase) (a : Nat→Bool) :
    expand (anchorTable root q) a q.1.1=(a root ^^ q.2.1) := by
  simp [expand,lookup,anchorTable]

private theorem anchor_expand_second (root : Nat) (q : AnchorCase) (a : Nat→Bool) (apart : q.1.1≠q.1.2) :
    expand (anchorTable root q) a q.1.2=(a root ^^ q.2.2) := by
  simp [expand,lookup,anchorTable,apart]

private theorem anchor_expand_other (root : Nat) (q : AnchorCase) (a : Nat→Bool) {v : Nat}
    (one : v≠q.1.1) (two : v≠q.1.2) :
    expand (anchorTable root q) a v=a v := by
  simp [expand,lookup,anchorTable,Ne.symm one,Ne.symm two]

theorem anchor_projection_exact (e : Energy) (root : Nat) (q : AnchorCase) (valid : anchorCaseValid root q) :
    Feasible (anchorProjection e root q)↔∃ a : Nat→Bool,
      anchorRelative root a q.1.1=q.2.1 ∧ anchorRelative root a q.1.2=q.2.2 ∧
      energyCost a e.2≤(e.1:ℚ) := by
  constructor
  · rintro ⟨a,paid⟩
    let t := expand (anchorTable root q) a
    have atRoot := anchor_expand_other root q a valid.2.1 valid.2.2
    have first : anchorRelative root t q.1.1=q.2.1 := by
      unfold anchorRelative t
      rw [atRoot,anchor_expand_first]
      cases a root <;> cases q.2.1 <;> rfl
    have second : anchorRelative root t q.1.2=q.2.2 := by
      unfold anchorRelative t
      rw [atRoot,anchor_expand_second root q a valid.1]
      cases a root <;> cases q.2.2 <;> rfl
    exact ⟨t,first,second,(Budget.transport_exact _ a e).mp paid⟩
  · rintro ⟨a,first,second,paid⟩
    have same : expand (anchorTable root q) a=a := by
      funext v
      by_cases one : v=q.1.1
      · subst v
        rw [anchor_expand_first,← first]
        unfold anchorRelative
        cases a root <;> cases a q.1.1 <;> rfl
      · by_cases two : v=q.1.2
        · subst v
          rw [anchor_expand_second root q a valid.1,← second]
          unfold anchorRelative
          cases a root <;> cases a q.1.2 <;> rfl
        · exact anchor_expand_other root q a one two
    exact ⟨a,(Budget.transport_exact _ a e).mpr (by rwa [same])⟩

def anchorCases (e : Energy) : List AnchorCase :=
  ((Recover.PairBoundary.candidates e.2).filter fun p=>p.1!=anchorRoot e && p.2!=anchorRoot e).flatMap
    fun p=>[(p,false,false),(p,false,true),(p,true,false),(p,true,true)]

theorem anchor_case_valid {e : Energy} {q : AnchorCase} (used : q∈anchorCases e) :
    anchorCaseValid (anchorRoot e) q := by
  obtain ⟨p,pm,qm⟩ := List.mem_flatMap.mp used
  obtain ⟨pm,away⟩ := List.mem_filter.mp pm
  have apart := Nat.ne_of_lt (Recover.PairBoundary.candidate_spec.mp pm).2.2
  simp only [Bool.and_eq_true,bne_iff_ne] at away
  have eq : q.1=p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at qm
    rcases qm with rfl|rfl|rfl|rfl <;> rfl
  rw [anchorCaseValid,eq]
  exact ⟨apart,Ne.symm away.1,Ne.symm away.2⟩

def anchorReports (e : Energy) : List AnchorReport :=
  (anchorCases e).map fun q=>(q,rawBooleanDecide (anchorProjection e (anchorRoot e) q))

def anchorClause (q : AnchorCase) : Clause Nat := [(q.1.1,!q.2.1),(q.1.2,!q.2.2)]

def anchorFormula (e : Energy) (rs : List AnchorReport) : CNF Nat :=
  [(anchorRoot e,false)]::((rs.filter fun r=>r.2==some false).map fun r=>anchorClause r.1)

private theorem anchor_clause_eval (q : AnchorCase) (a : Nat→Bool) :
    (anchorClause q).eval a=true↔¬(a q.1.1=q.2.1 ∧ a q.1.2=q.2.2) := by
  cases x : a q.1.1 <;> cases y : a q.1.2 <;> cases b : q.2.1 <;> cases c : q.2.2 <;>
    simp [anchorClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,b,c]

theorem anchor_formula_width (e : Energy) (rs : List AnchorReport) :
    ∀ c∈anchorFormula e rs,c.length≤2 := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl|mem
  · simp
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    simp [anchorClause]

theorem anchor_report_true {e : Energy} {r : AnchorReport} (rm : r∈anchorReports e) (pass : r.2=some true) :
    Feasible e := by
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨a,_,_,paid⟩ := (anchor_projection_exact e (anchorRoot e) q (anchor_case_valid qm)).mp
    ((raw_boolean_decide_exact pass).mp rfl)
  exact ⟨a,paid⟩

theorem anchor_formula_fit {e : Energy} {a : Nat→Bool} (paid : energyCost a e.2≤(e.1:ℚ)) :
    (anchorFormula e (anchorReports e)).eval (anchorRelative (anchorRoot e) a)=true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c mem
  rcases List.mem_cons.mp mem with rfl|mem
  · simp [anchorRelative,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨seen,off⟩ := List.mem_filter.mp rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp seen
    apply (anchor_clause_eval _ _).mpr
    rintro ⟨first,second⟩
    have f := (anchor_projection_exact e (anchorRoot e) q (anchor_case_valid qm)).mpr ⟨a,first,second,paid⟩
    exact Bool.false_ne_true ((raw_boolean_decide_exact (beq_iff_eq.mp off)).mpr f)

theorem anchor_formula_reject {e : Energy} (bad : TwoSAT.solve (anchorFormula e (anchorReports e))=false) :
    ¬Feasible e := by
  rintro ⟨a,paid⟩
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨anchor_formula_width _ _,_,anchor_formula_fit paid⟩
  rw [bad] at yes
  contradiction

def anchorParityClauses (p : Key) (b : Bool) : CNF Nat :=
  if b then [[(p.1,true),(p.2,true)],[(p.1,false),(p.2,false)]]
  else [[(p.1,false),(p.2,true)],[(p.1,true),(p.2,false)]]

theorem anchor_parity_clauses_width (p : Key) (b : Bool) :
    ∀ c∈anchorParityClauses p b,c.length≤2 := by
  cases b <;> intro c mem <;> simp [anchorParityClauses] at mem <;> rcases mem with rfl|rfl <;> simp

theorem anchor_parity_clauses_eval (p : Key) (b : Bool) (a : Nat→Bool) :
    (anchorParityClauses p b).eval a=true↔Recover.PairBoundary.relative p a=b := by
  cases x : a p.1 <;> cases y : a p.2 <;> cases b <;>
    simp [anchorParityClauses,Recover.PairBoundary.relative,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem anchor_relative_parity (root : Nat) (a : Nat→Bool) (p : Key) :
    Recover.PairBoundary.relative p (anchorRelative root a)=Recover.PairBoundary.relative p a := by
  unfold Recover.PairBoundary.relative anchorRelative
  cases a root <;> cases a p.1 <;> cases a p.2 <;> rfl

def anchorPinOffer (f : CNF Nat) (p : Key) : Pins :=
  if TwoSAT.solve (f++anchorParityClauses p false)=false then [(p,true)]
  else if TwoSAT.solve (f++anchorParityClauses p true)=false then [(p,false)]
  else []

def anchorPins (e : Energy) (f : CNF Nat) : Pins :=
  (Recover.PairBoundary.candidates e.2).flatMap (anchorPinOffer f)

private theorem anchor_pin_offer_spec {f : CNF Nat} {p : Key} {v : Key×Bool}
    (vm : v∈anchorPinOffer f p) :
    v.1=p ∧ TwoSAT.solve (f++anchorParityClauses v.1 (!v.2))=false := by
  unfold anchorPinOffer at vm
  split at vm
  · rename_i h
    rcases List.mem_singleton.mp vm with rfl
    exact ⟨rfl,h⟩
  · split at vm
    · rename_i h
      rcases List.mem_singleton.mp vm with rfl
      exact ⟨rfl,h⟩
    · contradiction

theorem anchor_pin_spec {e : Energy} {f : CNF Nat} {v : Key×Bool}
    (vm : v∈anchorPins e f) :
    v.1∈Recover.PairBoundary.candidates e.2 ∧ TwoSAT.solve (f++anchorParityClauses v.1 (!v.2))=false := by
  obtain ⟨p,pm,vm⟩ := List.mem_flatMap.mp vm
  obtain ⟨eq,off⟩ := anchor_pin_offer_spec vm
  exact ⟨eq ▸ pm,off⟩

theorem anchor_pins_fit {e : Energy} {a : Nat→Bool} (paid : energyCost a e.2≤(e.1:ℚ)) :
    (equations (anchorPins e (anchorFormula e (anchorReports e)))).Holds a := by
  let f := anchorFormula e (anchorReports e)
  let g := anchorRelative (anchorRoot e) a
  have fOK : f.eval g=true := anchor_formula_fit paid
  apply (pins_hold _ _).mpr
  intro v vm
  obtain ⟨_,off⟩ := anchor_pin_spec vm
  change Recover.PairBoundary.relative v.1 a=v.2
  by_contra wrong
  have other : Recover.PairBoundary.relative v.1 a= !v.2 := by
    cases h : Recover.PairBoundary.relative v.1 a <;> cases k : v.2 <;> simp_all
  have gRel : Recover.PairBoundary.relative v.1 g= !v.2 := by
    rw [anchor_relative_parity (anchorRoot e) a v.1] 
    exact other
  have eval : (f++anchorParityClauses v.1 (!v.2)).eval g=true := by
    rw [CNF.eval_append,fOK,(anchor_parity_clauses_eval _ _ _).mpr gRel]
    rfl
  have thin : ∀ c∈f++anchorParityClauses v.1 (!v.2),c.length≤2 := by
    intro c mem
    rcases List.mem_append.mp mem with old|new
    · exact anchor_formula_width _ _ c old
    · exact anchor_parity_clauses_width _ _ c new
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨thin,g,eval⟩
  rw [off] at yes
  contradiction

theorem anchor_contract_exact (e : Energy) :
    Feasible (Budget.contract e (anchorPins e (anchorFormula e (anchorReports e))))↔Feasible e :=
  Budget.contract_exact_of_fit (fun _ paid=>anchor_pins_fit paid)

theorem anchor_contract_strict (e : Energy) (f : CNF Nat) (ne : anchorPins e f≠[]) :
    fuel (Budget.contract e (anchorPins e f))<fuel e := by
  obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil _ ne
  exact parity_contract_strict (p:=v.1) (b:=v.2) vm (anchor_pin_spec vm).1

def anchorWitnessCheck (e : Energy) (f : CNF Nat) : Bool :=
  decide (evalInteger e.2 (TwoSAT.assignment f)≤e.1)

theorem anchor_witness_sound {e : Energy} {f : CNF Nat} (hit : anchorWitnessCheck e f=true) :
    Feasible e := by
  refine ⟨TwoSAT.assignment f,?_⟩
  rw [← evalInteger_exact]
  exact_mod_cast (of_decide_eq_true hit : evalInteger e.2 (TwoSAT.assignment f)≤e.1)

def anchorFeedbackBatch (e : Energy) : ParityFeedbackState :=
  let rs := anchorReports e
  let f := anchorFormula e rs
  if rs.any (fun r=>r.2==some true) then Sum.inl true
  else if !TwoSAT.solve f then Sum.inl false
  else if anchorWitnessCheck e f then Sum.inl true
  else
    let ps := anchorPins e f
    if ps.isEmpty then Sum.inr e else Sum.inr (Budget.contract e ps)

theorem anchor_feedback_batch_exact (e : Energy) :
    parityStateFeasible (anchorFeedbackBatch e)↔Feasible e := by
  let f := anchorFormula e (anchorReports e)
  by_cases sat : (anchorReports e).any (fun r=>r.2==some true)=true
  · obtain ⟨r,rm,pass⟩ := List.any_eq_true.mp sat
    have yes := anchor_report_true rm (beq_iff_eq.mp pass)
    simp [anchorFeedbackBatch,sat,parityStateFeasible,yes]
  · cases fit : TwoSAT.solve f with
    | false =>
      have no := anchor_formula_reject fit
      simp [anchorFeedbackBatch,f,sat,fit,parityStateFeasible,no]
    | true =>
      by_cases witness : anchorWitnessCheck e f=true
      · have yes := anchor_witness_sound witness
        simp [anchorFeedbackBatch,f,sat,fit,witness,parityStateFeasible,yes]
      · cases empty : (anchorPins e f).isEmpty with
        | true => simp [anchorFeedbackBatch,f,sat,fit,witness,empty,parityStateFeasible]
        | false => simpa [anchorFeedbackBatch,f,sat,fit,witness,empty,parityStateFeasible] using anchor_contract_exact e

theorem anchor_feedback_batch_pending {e r : Energy} (hit : anchorFeedbackBatch e=Sum.inr r) :
    (r=e∨fuel r<fuel e) ∧ Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  let f := anchorFormula e (anchorReports e)
  by_cases sat : (anchorReports e).any (fun r=>r.2==some true)=true
  · simp [anchorFeedbackBatch,sat] at hit
  · cases fit : TwoSAT.solve f with
    | false => simp [anchorFeedbackBatch,f,sat,fit] at hit
    | true =>
      by_cases witness : anchorWitnessCheck e f=true
      · simp [anchorFeedbackBatch,f,sat,fit,witness] at hit
      · cases empty : (anchorPins e f).isEmpty with
        | true =>
          have eq : e=r := by simpa [anchorFeedbackBatch,f,sat,fit,witness,empty] using hit
          subst r
          exact ⟨Or.inl rfl,le_rfl,le_rfl,fun _ h=>h⟩
        | false =>
          have eq : Budget.contract e (anchorPins e f)=r := by
            simpa [anchorFeedbackBatch,f,sat,fit,witness,empty] using hit
          subst r
          have ne : anchorPins e f≠[] := by intro h; simp [h] at empty
          exact ⟨Or.inr (anchor_contract_strict e f ne),Budget.transport_mass _ _,
            Budget.transport_count _ _,fun _ h=>(Budget.contract_names h).1⟩

#print axioms anchor_projection_exact
#print axioms anchor_formula_fit
#print axioms anchor_formula_reject
#print axioms anchor_pins_fit
#print axioms anchor_feedback_batch_exact
#print axioms anchor_feedback_batch_pending

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
