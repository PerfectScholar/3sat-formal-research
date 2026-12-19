import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmScopeFeedbackNative
import ResidualNAEQuadraticCliquePairBoundaryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Iteration
open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins Table equations pins_hold graph rep rep_eq_of_linked expand lookup)

set_option maxHeartbeats 3500000

def parityProjection (e : Energy) (p : Key) (b : Bool) : Energy :=
  Budget.transport (Recover.PairBoundary.identification p b) e

private theorem parity_expand_second (p : Key) (b : Bool) (a : Nat→Bool) :
    expand (Recover.PairBoundary.identification p b) a p.2=(a p.1 ^^ b) := by
  simp [expand,Recover.PairBoundary.identification,lookup]

private theorem parity_expand_other (p : Key) (b : Bool) (a : Nat→Bool) {x : Nat} (off : x≠p.2) :
    expand (Recover.PairBoundary.identification p b) a x=a x := by
  simp [expand,Recover.PairBoundary.identification,lookup,Ne.symm off]

theorem parity_projection_exact (e : Energy) (p : Key) (b : Bool) (apart : p.1≠p.2) :
    Feasible (parityProjection e p b)↔
      ∃ a : Nat→Bool,Recover.PairBoundary.relative p a=b ∧ energyCost a e.2≤(e.1:ℚ) := by
  constructor
  · rintro ⟨a,paid⟩
    let out := expand (Recover.PairBoundary.identification p b) a
    have rel : Recover.PairBoundary.relative p out=b := by
      unfold out Recover.PairBoundary.relative
      rw [parity_expand_second,parity_expand_other p b a apart]
      cases a p.1 <;> cases b <;> rfl
    exact ⟨out,rel,(Budget.transport_exact _ a e).mp paid⟩
  · rintro ⟨a,rel,paid⟩
    have eq : expand (Recover.PairBoundary.identification p b) a=a := by
      funext x
      by_cases same : x=p.2
      · subst x
        rw [parity_expand_second,← rel]
        unfold Recover.PairBoundary.relative
        cases a p.1 <;> cases a p.2 <;> rfl
      · exact parity_expand_other p b a same
    exact ⟨a,(Budget.transport_exact _ a e).mpr (by rwa [eq])⟩

theorem parity_projection_feasible_cases (e : Energy) (p : Key) (apart : p.1≠p.2) :
    Feasible e↔Feasible (parityProjection e p false)∨Feasible (parityProjection e p true) := by
  constructor
  · rintro ⟨a,paid⟩
    cases rel : Recover.PairBoundary.relative p a
    · exact Or.inl ((parity_projection_exact e p false apart).mpr ⟨a,rel,paid⟩)
    · exact Or.inr ((parity_projection_exact e p true apart).mpr ⟨a,rel,paid⟩)
  · rintro (f|f)
    · obtain ⟨a,_,paid⟩ := (parity_projection_exact e p false apart).mp f
      exact ⟨a,paid⟩
    · obtain ⟨a,_,paid⟩ := (parity_projection_exact e p true apart).mp f
      exact ⟨a,paid⟩

abbrev ParityReport := Key×(Option Bool×Option Bool)

def parityReport (e : Energy) (p : Key) : ParityReport :=
  (p,rawBooleanDecide (parityProjection e p false),rawBooleanDecide (parityProjection e p true))

def parityReports (e : Energy) : List ParityReport :=
  (Recover.PairBoundary.candidates e.2).map (parityReport e)

def parityReportSat (r : ParityReport) : Bool := r.2.1==some true || r.2.2==some true

def parityReportReject (r : ParityReport) : Bool := r.2.1==some false && r.2.2==some false

def parityReportPins (r : ParityReport) : Pins :=
  if r.2.1==some false then [(r.1,true)]
  else if r.2.2==some false then [(r.1,false)]
  else []

def parityFeedbackPins (e : Energy) : Pins :=
  (parityReports e).flatMap parityReportPins

theorem parity_report_sat_sound {e : Energy} {r : ParityReport} (used : r∈parityReports e)
    (hit : parityReportSat r=true) : Feasible e := by
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp used
  have apart := Nat.ne_of_lt (Recover.PairBoundary.candidate_spec.mp pm).2.2
  simp only [parityReportSat,parityReport,Bool.or_eq_true,beq_iff_eq] at hit
  apply (parity_projection_feasible_cases e p apart).mpr
  rcases hit with left|right
  · exact Or.inl ((raw_boolean_decide_exact left).mp rfl)
  · exact Or.inr ((raw_boolean_decide_exact right).mp rfl)

theorem parity_report_reject_sound {e : Energy} {r : ParityReport} (used : r∈parityReports e)
    (hit : parityReportReject r=true) : ¬Feasible e := by
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp used
  have apart := Nat.ne_of_lt (Recover.PairBoundary.candidate_spec.mp pm).2.2
  simp only [parityReportReject,parityReport,Bool.and_eq_true,beq_iff_eq] at hit
  intro feasible
  rcases (parity_projection_feasible_cases e p apart).mp feasible with left|right
  · exact Bool.false_ne_true ((raw_boolean_decide_exact hit.1).mpr left)
  · exact Bool.false_ne_true ((raw_boolean_decide_exact hit.2).mpr right)

private theorem parity_report_pin_cases {e : Energy} {p : Key} {v : Key×Bool}
    (mem : v∈parityReportPins (parityReport e p)) :
    v.1=p ∧ rawBooleanDecide (parityProjection e p (!v.2))=some false := by
  unfold parityReportPins parityReport at mem
  split at mem
  · rename_i left
    rcases List.mem_singleton.mp mem with rfl
    exact ⟨rfl,beq_iff_eq.mp left⟩
  · split at mem
    · rename_i right
      rcases List.mem_singleton.mp mem with rfl
      exact ⟨rfl,beq_iff_eq.mp right⟩
    · contradiction

theorem parity_feedback_pin_spec {e : Energy} {v : Key×Bool} (mem : v∈parityFeedbackPins e) :
    v.1∈Recover.PairBoundary.candidates e.2 ∧
      rawBooleanDecide (parityProjection e v.1 (!v.2))=some false := by
  obtain ⟨r,rm,vm⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨eq,bad⟩ := parity_report_pin_cases vm
  rw [eq]
  exact ⟨pm,bad⟩

theorem parity_feedback_pins_fit {e : Energy} {a : Nat→Bool} (paid : energyCost a e.2≤(e.1:ℚ)) :
    (equations (parityFeedbackPins e)).Holds a := by
  apply (pins_hold _ _).mpr
  intro v vm
  obtain ⟨pm,bad⟩ := parity_feedback_pin_spec vm
  have apart := Nat.ne_of_lt (Recover.PairBoundary.candidate_spec.mp pm).2.2
  by_cases eq : Recover.PairBoundary.relative v.1 a=v.2
  · exact eq
  · have other : Recover.PairBoundary.relative v.1 a= !v.2 := by
      cases h : Recover.PairBoundary.relative v.1 a <;> cases k : v.2 <;> simp_all
    have f := (parity_projection_exact e v.1 (!v.2) apart).mpr ⟨a,other,paid⟩
    exact (Bool.false_ne_true ((raw_boolean_decide_exact bad).mpr f)).elim

theorem parity_feedback_contract_exact (e : Energy) :
    Feasible (Budget.contract e (parityFeedbackPins e))↔Feasible e :=
  Budget.contract_exact_of_fit (fun _ paid=>parity_feedback_pins_fit paid)

theorem parity_feedback_inconsistent {e : Energy}
    (bad : XORSAT.solve (equations (parityFeedbackPins e))=false) : ¬Feasible e := by
  rintro ⟨a,paid⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,parity_feedback_pins_fit paid⟩
  rw [bad] at yes
  contradiction

theorem parity_contract_strict {e : Energy} {ps : Pins} {p : Key} {b : Bool}
    (pin : (p,b)∈ps) (used : p∈Recover.PairBoundary.candidates e.2) :
    fuel (Budget.contract e ps)<fuel e := by
  obtain ⟨one,two,lt⟩ := Recover.PairBoundary.candidate_spec.mp used
  have joined : Linked (graph ps) p.1 p.2 := Relation.EqvGen.rel _ _ (List.mem_map_of_mem pin)
  have common := rep_eq_of_linked one joined
  have proper : (liveNames (Budget.contract e ps).2).toFinset⊂(liveNames e.2).toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hv=>List.mem_toFinset.mpr (Budget.contract_names (List.mem_toFinset.mp hv)).1,?_⟩
    intro eq
    have keep (u : Nat) (hu : u∈liveNames e.2) : u∈liveNames (Budget.contract e ps).2 := by
      exact List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hu)
    rw [(Budget.contract_names (keep _ one)).2,(Budget.contract_names (keep _ two)).2] at common
    exact (Nat.ne_of_lt lt) common
  have short := Finset.card_lt_card proper
  simpa only [fuel,List.toFinset_card_of_nodup (live_nodup _)] using short

theorem parity_feedback_contract_strict (e : Energy) (nonempty : parityFeedbackPins e≠[]) :
    fuel (Budget.contract e (parityFeedbackPins e))<fuel e := by
  obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact parity_contract_strict (p:=v.1) (b:=v.2) vm (parity_feedback_pin_spec vm).1

abbrev ParityFeedbackState := Bool⊕Energy

def parityFeedbackBatch (e : Energy) : ParityFeedbackState :=
  let rs := parityReports e
  if rs.any parityReportSat then Sum.inl true
  else if rs.any parityReportReject then Sum.inl false
  else
    let ps := parityFeedbackPins e
    if ps.isEmpty then Sum.inr e
    else if XORSAT.solve (equations ps) then Sum.inr (Budget.contract e ps)
    else Sum.inl false

def parityStateFeasible : ParityFeedbackState→Prop
  | .inl b=>b=true
  | .inr e=>Feasible e

theorem parity_feedback_batch_exact (e : Energy) :
    parityStateFeasible (parityFeedbackBatch e)↔Feasible e := by
  by_cases yes : (parityReports e).any parityReportSat=true
  · obtain ⟨r,rm,pass⟩ := List.any_eq_true.mp yes
    have f := parity_report_sat_sound rm pass
    simp [parityFeedbackBatch,yes,parityStateFeasible,f]
  · by_cases no : (parityReports e).any parityReportReject=true
    · obtain ⟨r,rm,pass⟩ := List.any_eq_true.mp no
      have f := parity_report_reject_sound rm pass
      simp [parityFeedbackBatch,yes,no,parityStateFeasible,f]
    · cases empty : (parityFeedbackPins e).isEmpty with
      | true => simp [parityFeedbackBatch,yes,no,empty,parityStateFeasible]
      | false =>
        cases fit : XORSAT.solve (equations (parityFeedbackPins e)) with
        | false =>
          have f := parity_feedback_inconsistent fit
          simp [parityFeedbackBatch,yes,no,empty,fit,parityStateFeasible,f]
        | true =>
          simpa [parityFeedbackBatch,yes,no,empty,fit,parityStateFeasible] using parity_feedback_contract_exact e

theorem parity_feedback_batch_pending {e r : Energy} (hit : parityFeedbackBatch e=Sum.inr r) :
    (r=e∨fuel r<fuel e) ∧ Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  by_cases yes : (parityReports e).any parityReportSat=true
  · simp [parityFeedbackBatch,yes] at hit
  · by_cases no : (parityReports e).any parityReportReject=true
    · simp [parityFeedbackBatch,yes,no] at hit
    · cases empty : (parityFeedbackPins e).isEmpty with
      | true =>
        have eq : e=r := by simpa [parityFeedbackBatch,yes,no,empty] using hit
        subst r
        exact ⟨Or.inl rfl,le_rfl,le_rfl,fun _ h=>h⟩
      | false =>
        cases fit : XORSAT.solve (equations (parityFeedbackPins e)) with
        | false => simp [parityFeedbackBatch,yes,no,empty,fit] at hit
        | true =>
          have eq : Budget.contract e (parityFeedbackPins e)=r := by
            simpa [parityFeedbackBatch,yes,no,empty,fit] using hit
          subst r
          have ne : parityFeedbackPins e≠[] := by intro h; simp [h] at empty
          exact ⟨Or.inr (parity_feedback_contract_strict e ne),Budget.transport_mass _ _,
            Budget.transport_count _ _,fun _ h=>(Budget.contract_names h).1⟩

#print axioms parity_projection_exact
#print axioms parity_feedback_pins_fit
#print axioms parity_feedback_contract_strict
#print axioms parity_feedback_batch_exact
#print axioms parity_feedback_batch_pending

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
