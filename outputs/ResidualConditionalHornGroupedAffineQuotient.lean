import ResidualConditionalHornGroupedCompactAffine
import ResidualComponentCutAffineQuotientNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ClauseHull.Formula (unitPins eval_unitPins)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SemanticSupport
open ParityReach (Edge)

set_option maxRecDepth 19500
set_option maxHeartbeats 4750000

abbrev Flags := Bool × List Edge

def full (f ls : Rows) (h : Row) : Rows :=
  let ps := pins ls h
  unitPins ps ++ f.restrictList ps

theorem full_sound {f : Rows} {h : Row} {a : Nat → Bool}
    (model : f.eval a = true) (off : h.eval a = false) : (full f (layouts f) h).eval a = true := by
  have agrees := false_head_forces_pins model off
  rw [full,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(eval_unitPins ..).mpr agrees,?_⟩
  rw [CNF.eval_restrictList,SourceBackdoor.assignment_fixes _ _ agrees,model]

def evidence (es : XORSAT.System) (f : Rows) : Flags :=
  let jobs := ComponentCutAffineQuotient.candidates f
  let info := AffineSharedElimination.run (es,jobs.map ComponentCutAffineQuotient.equation)
  (info.1,ComponentCutAffineQuotient.selected (jobs,info.2))

theorem evidence_live (es : XORSAT.System) (f : Rows) :
    (evidence es f).1 = true ↔ XORSAT.Satisfiable es :=
  AffineSharedElimination.run_live _

theorem evidence_iff {es : XORSAT.System} {f : Rows} {e : Edge} :
    e ∈ (evidence es f).2 ↔ e ∈ ComponentCutAffineQuotient.candidates f ∧
      ∀ a, es.Holds a → (ComponentCutAffineQuotient.equation e).Holds a := by
  let jobs := ComponentCutAffineQuotient.candidates f
  let qs := jobs.map ComponentCutAffineQuotient.equation
  change e ∈ ComponentCutAffineQuotient.selected (jobs,(AffineSharedElimination.run (es,qs)).2) ↔ _
  rw [ComponentCutAffineQuotient.selected_iff]
  constructor
  · rintro ⟨i,tag,passed⟩
    obtain ⟨q,atI,proved⟩ := (AffineSharedElimination.run_replies (es,qs) i).mp passed
    have eq : qs[i]? = some (ComponentCutAffineQuotient.equation e) := by simp [qs,tag]
    rw [eq] at atI
    exact ⟨List.mem_of_getElem? tag,Option.some.inj atI ▸ proved⟩
  · rintro ⟨listed,proved⟩
    obtain ⟨i,tag⟩ := List.mem_iff_getElem?.mp listed
    change jobs[i]? = some e at tag
    exact ⟨i,tag,(AffineSharedElimination.run_replies (es,qs) i).mpr
      ⟨_,by simp [qs,tag],proved⟩⟩

theorem derived_pins {es : XORSAT.System} {f : Rows} {a : Nat → Bool}
    (model : es.Holds a) : ∀ l ∈ ComponentCutAffineQuotient.pins (evidence es f).2,a l.1 = l.2 := by
  intro l used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,test⟩ := List.mem_filter.mp he
  have same : e.1 = e.2.1 := beq_iff_eq.mp test
  simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds,same] using
    (evidence_iff.mp listed).2 a model

theorem derived_links {es : XORSAT.System} {f : Rows} {a : Nat → Bool}
    (model : es.Holds a) : ∀ e ∈ ComponentCutAffineQuotient.links (evidence es f).2,
      (a e.1 ^^ a e.2.1) = e.2.2 := by
  intro e used
  obtain ⟨listed,apart⟩ := List.mem_filter.mp used
  have ne : e.1 ≠ e.2.1 := by simpa [ComponentCutAffineQuotient.diagonal] using apart
  simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds,ne,Bool.add_eq_xor] using
    (evidence_iff.mp listed).2 a model

def rewrite (f : Rows) (tags : List Edge) : Rows :=
  BinaryQuotient.contract (f.restrictList (ComponentCutAffineQuotient.pins tags))
    (ComponentCutAffineQuotient.links tags)

theorem rewrite_sound {f : Rows} {es : XORSAT.System} {a : Nat → Bool}
    (model : f.eval a = true) (aff : es.Holds a) :
    (rewrite f (evidence es f).2).eval a = true := by
  let f' := f.restrictList (ComponentCutAffineQuotient.pins (evidence es f).2)
  have old : f'.eval a = true := by
    change (f.restrictList _).eval a = true
    rw [CNF.eval_restrictList,SourceBackdoor.assignment_fixes _ _ (derived_pins aff),model]
  change CNF.eval a ((HornPair.clean (HornPair.quotientWith f'
    (ComponentCutAffineQuotient.links (evidence es f).2))).dedup) = true
  rw [CNF.eval_eq_true_iff]
  intro r used
  have same := HornPair.quotientWith_model (f := f')
    (es := ComponentCutAffineQuotient.links (evidence es f).2) old (derived_links aff)
  have after : (HornPair.clean (HornPair.quotientWith f'
      (ComponentCutAffineQuotient.links (evidence es f).2))).eval a = true := by
    rw [HornPair.clean_eval,same]
  exact (CNF.eval_eq_true_iff ..).mp after r (List.mem_dedup.mp used)

def work (es : XORSAT.System) (f : Rows) : XORSAT.System :=
  Compact.joint (es,binary f)

def blocked (es : XORSAT.System) (f : Rows) : Bool :=
  let signs := evidence (work es f) f
  !signs.1 || !TwoSAT.solve (binary (rewrite f signs.2))

theorem blocked_sound {es : XORSAT.System} {f : Rows} (no : blocked es f = true)
    {a : Nat → Bool} (aff : es.Holds a) (model : f.eval a = true) : False := by
  have shape : ∀ r ∈ binary f,r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have short : (binary f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)
  have joint : (work es f).Holds a :=
    (Compact.joint_exact (es,binary f) shape a).mpr (joint_holds (s := (es,binary f)) shape aff short)
  have live : (evidence (work es f) f).1 = true := (evidence_live ..).mpr ⟨a,joint⟩
  have simplified := rewrite_sound model joint
  have checked : TwoSAT.solve (binary (rewrite f (evidence (work es f) f).2)) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2,
      ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (CNF.eval_eq_true_iff ..).mp simplified r (List.mem_filter.mp hr).1)⟩⟩
  simp [blocked,live,checked] at no

def setup (f : Rows) : Input :=
  let ls := layouts f
  (AffineCertificate.extract f,binary f,
    (heads ls).map (fun h => (h,full f ls h)))

def check (es : XORSAT.System) (facts : Rows) (g : Group) : Bool := blocked es (g.2 ++ facts)

def learn (p : Input) : Rows :=
  (p.2.2.filter (check p.1 p.2.1)).map Prod.fst

def updated (p : Input) : Rows := p.2.1 ++ learn p

theorem learned_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true) :
    (updated (setup f)).eval a = true := by
  have factsModel : (setup f).2.1.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)
  rw [updated,CNF.eval_append,Bool.and_eq_true]
  refine ⟨factsModel,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro h used
  obtain ⟨g,kept,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,rejected⟩ := List.mem_filter.mp kept
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp listed
  cases off : h.eval a
  · exact (blocked_sound rejected (AffineCertificate.extract_holds model)
      (by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨full_sound model off,factsModel⟩)).elim
  · rfl

theorem learned_width (f : Rows) : ∀ r ∈ updated (setup f),r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with original | learned
  · exact of_decide_eq_true (List.mem_filter.mp original).2
  · obtain ⟨g,kept,rfl⟩ := List.mem_map.mp learned
    obtain ⟨h,offered,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
    exact head_width offered

theorem adds_head {f : Rows} {h : Row} (offered : h ∈ heads (layouts f))
    (reject : blocked (AffineCertificate.extract f) (full f (layouts f) h ++ binary f) = true) :
    h ∈ updated (setup f) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(h,full f (layouts f) h),List.mem_filter.mpr ⟨List.mem_map_of_mem offered,reject⟩,rfl⟩

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then finish f (updated (setup f)) else none

theorem attempt_exact {f : Rows} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold attempt at hit
  split at hit
  next valid =>
    have width : WidthThree f := fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right width]
    unfold finish at hit
    split at hit
    · exact (TwoTerminal.finishBinary_sound hit).trans
        (exists_congr (fun _ => FusionClosure.reduced_exact learned_sound))
    next no =>
      obtain rfl := (Option.some.inj hit).symm
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,model⟩
      exact no ((TwoSAT.solve_eq_true_iff _).mpr ⟨learned_width f,⟨a,learned_sound model⟩⟩)
  · contradiction

def solve (f : Rows) : Option Bool := (attempt f).orElse (fun _ => Compact.solve f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases first : attempt f with
  | none => exact Compact.solve_exact (by simpa [solve,first] using hit)
  | some c => exact attempt_exact (first.trans (by simpa [solve,first] using hit))

#print axioms full_sound
#print axioms evidence_iff
#print axioms rewrite_sound
#print axioms blocked_sound
#print axioms adds_head
#print axioms attempt_exact
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient
