import ResidualConditionalHornGroupedAffineQuotient

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ClauseHull.Formula (unitPins eval_unitPins)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SemanticSupport
open ParityReach (Edge)

set_option maxRecDepth 19500
set_option maxHeartbeats 4500000

abbrev Votes := List (Row × Option Bool)

theorem full_exact {f : Rows} {h : Row} {a : Nat → Bool} :
    (full f (layouts f) h).eval a = true ↔ f.eval a = true ∧ h.eval a = false := by
  refine ⟨?_,fun h => full_sound h.1 h.2⟩
  intro model
  rw [full,CNF.eval_append,Bool.and_eq_true] at model
  have agrees := (eval_unitPins ..).mp model.1
  have source := model.2
  rw [CNF.eval_restrictList,SourceBackdoor.assignment_fixes _ _ agrees] at source
  exact ⟨source,pins_false_head agrees⟩

theorem seeded_exact {f : Rows} {h : Row} {a : Nat → Bool} :
    (full f (layouts f) h ++ binary f).eval a = true ↔ f.eval a = true ∧ h.eval a = false := by
  rw [CNF.eval_append,Bool.and_eq_true,full_exact]
  refine ⟨And.left,fun model => ⟨model,?_⟩⟩
  exact (CNF.eval_eq_true_iff ..).mpr
    (fun r used => (CNF.eval_eq_true_iff ..).mp model.1 r (List.mem_filter.mp used).1)

def restore (f : Rows) (tags : List Edge) (a : Nat → Bool) : Nat → Bool :=
  let ps := ComponentCutAffineQuotient.pins tags
  let board := f.restrictList ps
  let es := ComponentCutAffineQuotient.links tags
  CNF.applyAssignList ps (SignedPropagationSubstitution.restore (HornPair.assignmentAt board es) a)

theorem rewrite_eval (f : Rows) (tags : List Edge) (a : Nat → Bool) :
    (rewrite f tags).eval a = f.eval (restore f tags a) := by
  let ps := ComponentCutAffineQuotient.pins tags
  let board := f.restrictList ps
  let es := ComponentCutAffineQuotient.links tags
  let raw := HornPair.quotientWith board es
  have dedup : CNF.eval a (HornPair.clean raw).dedup = (HornPair.clean raw).eval a := by
    apply Bool.eq_iff_iff.mpr
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [List.mem_dedup]
  change CNF.eval a (HornPair.clean raw).dedup = _
  rw [dedup,HornPair.clean_eval,show raw.eval a = board.eval
    (SignedPropagationSubstitution.restore (HornPair.assignmentAt board es) a) from
      HornPair.quotientWith_lift board es a]
  exact CNF.eval_restrictList f ps _

theorem work_holds {es : XORSAT.System} {f : Rows} {a : Nat → Bool}
    (known : es.Holds a) (model : f.eval a = true) : (work es f).Holds a := by
  have thin : ∀ r ∈ binary f,r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have short : (binary f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr
      (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)
  exact (Compact.joint_exact (es,binary f) thin a).mpr
    (joint_holds (s := (es,binary f)) thin known short)

def summary (es : XORSAT.System) (f : Rows) : Bool × Rows :=
  let signs := evidence (work es f) f
  (signs.1,rewrite f signs.2)

theorem summary_exact {es : XORSAT.System} {f : Rows}
    (known : ∀ a, f.eval a = true → es.Holds a) :
    (summary es f).2.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(rewrite_eval ..).symm.trans model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,rewrite_sound model (work_holds (known a model) model)⟩

theorem summary_branch {f : Rows} {h : Row} :
    (summary (AffineCertificate.extract f) (full f (layouts f) h ++ binary f)).2.Satisfiable ↔
      ∃ a, f.eval a = true ∧ h.eval a = false :=
  (summary_exact (fun _ model => AffineCertificate.extract_holds (seeded_exact.mp model).1)).trans
    (exists_congr (fun _ => seeded_exact))

def inspectBoard (p : Bool × Rows) : Option Bool :=
  if !p.1 || !TwoSAT.solve (binary p.2) then some false
  else if p.2.all (fun r => decide (r.length ≤ 2)) then some true else none

def inspect (es : XORSAT.System) (f : Rows) : Option Bool :=
  inspectBoard (summary es f)

theorem inspect_reject {es : XORSAT.System} {f : Rows} :
    inspect es f = some false ↔ blocked es f = true := by
  change (if blocked es f then some false
    else if (summary es f).2.all (fun r => decide (r.length ≤ 2)) then some true else none) = some false ↔ _
  cases blocked es f <;> simp

private theorem board_accepts {p : Bool × Rows} (yes : inspectBoard p = some true) : p.2.Satisfiable := by
  unfold inspectBoard at yes
  split at yes
  · contradiction
  next consistent =>
    split at yes
    next width =>
      have solve : TwoSAT.solve (binary p.2) = true := by
        cases check : TwoSAT.solve (binary p.2)
        · simp [check] at consistent
        · rfl
      have keep : binary p.2 = p.2 := List.filter_eq_self.mpr (List.all_eq_true.mp width)
      rw [keep] at solve
      exact ((TwoSAT.solve_eq_true_iff _).mp solve).2
    · contradiction

theorem inspect_accepts {es : XORSAT.System} {f : Rows} (yes : inspect es f = some true) :
    f.Satisfiable := by
  obtain ⟨a,model⟩ := board_accepts yes
  exact ⟨_,(rewrite_eval ..).symm.trans model⟩

theorem inspect_total {es : XORSAT.System} {f : Rows}
    (thin : ∀ r ∈ (summary es f).2, r.length ≤ 2) : (inspect es f).isSome = true := by
  have width : (summary es f).2.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (thin r hr))
  simp only [inspect,inspectBoard,width,ite_true]
  split <;> rfl

def scan (p : Input) : Votes :=
  p.2.2.map (fun g => (g.1,inspect p.1 (g.2 ++ p.2.1)))

def accepts (v : Row × Option Bool) : Bool := v.2 == some true
def rejects (v : Row × Option Bool) : Bool := v.2 == some false

def denials (vs : Votes) : Rows := (vs.filter rejects).map Prod.fst

private theorem denials_eq (p : Input) : denials (scan p) = learn p := by
  unfold denials scan learn
  rw [List.filter_map,List.map_map]
  congr 1
  apply List.filter_congr
  intro g _
  apply Bool.eq_iff_iff.mpr
  exact beq_iff_eq.trans inspect_reject

theorem vote_accepts {f : Rows} (yes : (scan (setup f)).any accepts = true) : f.Satisfiable := by
  obtain ⟨v,used,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨g,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp listed
  obtain ⟨a,model⟩ := inspect_accepts (beq_iff_eq.mp hit)
  exact ⟨a,(seeded_exact.mp model).1⟩

theorem accepts_head {f : Rows} {h : Row} (offered : h ∈ heads (layouts f))
    (yes : inspect (AffineCertificate.extract f) (full f (layouts f) h ++ binary f) = some true) :
    (scan (setup f)).any accepts = true := by
  apply List.any_eq_true.mpr
  refine ⟨(h,some true),?_,rfl⟩
  exact List.mem_map.mpr ⟨(h,full f (layouts f) h),List.mem_map_of_mem offered,
    congrArg (fun v => (h,v)) yes⟩

def route (f seed : Rows) (vs : Votes) : Option Bool :=
  if vs.any accepts then some true else finish f (seed ++ denials vs)

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := setup f
    route f p.2.1 (scan p)
  else none

theorem attempt_eq (f : Rows) :
    attempt f = if (f.all (fun r => decide (r.length ≤ 3)) && (scan (setup f)).any accepts)
      then some true else Quotient.attempt f := by
  by_cases width : f.all (fun r => decide (r.length ≤ 3)) = true
  · cases yes : (scan (setup f)).any accepts <;>
      simp [attempt,route,Quotient.attempt,width,yes,denials_eq,updated]
  · simp [attempt,Quotient.attempt,width]

theorem attempt_exact {f : Rows} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  rw [attempt_eq] at answer
  split at answer
  next live =>
    rw [Bool.and_eq_true] at live
    obtain ⟨width,hit⟩ := live
    obtain rfl := (Option.some.inj answer).symm
    exact ⟨fun _ => ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr),vote_accepts hit⟩,fun _ => rfl⟩
  · exact Quotient.attempt_exact answer

def solve (f : Rows) : Option Bool := (attempt f).orElse (fun _ => Compact.solve f)

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases done : attempt f with
  | none => exact Compact.solve_exact (by simpa [solve,done] using answer)
  | some c => exact attempt_exact (done.trans (by simpa [solve,done] using answer))

theorem solve_retains {f : Rows} {b : Bool} (old : Quotient.solve f = some b) :
    solve f = some b := by
  rw [solve,attempt_eq]
  split
  next yes =>
    rw [Bool.and_eq_true] at yes
    have shape := yes.1
    have sat := vote_accepts yes.2
    have bit : b = true := (Quotient.solve_exact old).mpr
      ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr),sat⟩
    subst b
    rfl
  · exact old

#print axioms full_exact
#print axioms rewrite_eval
#print axioms summary_branch
#print axioms inspect_reject
#print axioms inspect_total
#print axioms accepts_head
#print axioms attempt_eq
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor
