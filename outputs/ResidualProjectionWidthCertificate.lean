import ResidualLiteralSelector
import ResidualTernaryTable

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL
open BoundedPivot (Input)
open ConsequenceClosure (shortWords mem_shortWords signedNames signedNames_mem)
open TernaryTable (Sample assignment)

def Representable (k : Nat) (names : List Nat) (R : (Nat → Bool) → Prop) : Prop :=
  ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ k) ∧ g.vars ⊆ names ∧
    ∀ a, g.eval a = true ↔ R a

def Covered (k : Nat) (names : List Nat) (R : (Nat → Bool) → Prop) (a : Nat → Bool) : Prop :=
  ∀ xs : List Nat, xs.length ≤ k → xs ⊆ names →
    ∃ b, R b ∧ ∀ x ∈ xs, b x = a x

private theorem exclude_eval (xs : List Nat) (a b : Nat → Bool) :
    Clause.eval b (xs.map fun x => (x, !a x)) = false ↔ ∀ x ∈ xs, b x = a x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, Clause.eval_cons, Bool.or_eq_false_iff, ih, List.forall_mem_cons, Literal.eval]
    cases a x <;> cases b x <;> simp

theorem representable_iff (k : Nat) (names : List Nat) (R : (Nat → Bool) → Prop) :
    Representable k names R ↔ ∀ a, Covered k names R a → R a := by
  constructor
  · rintro ⟨g, width, scope, exactForm⟩ a covered
    apply (exactForm a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r member
    have inside : r.map Prod.fst ⊆ names := by
      intro x hx
      obtain ⟨⟨v, s⟩, seen, same⟩ := List.mem_map.mp hx
      change v = x at same
      exact scope (CNF.mem_vars.mpr ⟨r, member, s, same ▸ seen⟩)
    obtain ⟨b, model, agree⟩ := covered (r.map Prod.fst) (by simpa using width r member) inside
    have row := (CNF.eval_eq_true_iff ..).mp ((exactForm b).mpr model) r member
    obtain ⟨l, hl, yes⟩ := (Clause.eval_eq_true_iff ..).mp row
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l, hl, by simpa only [Literal.eval, ← agree l.1 (List.mem_map_of_mem hl)] using yes⟩
  · intro complete
    classical
    let g : CNF Nat := (shortWords (signedNames names) k).filter
      fun r => decide (∀ b, R b → r.eval b = true)
    refine ⟨g, fun r hr => (mem_shortWords.mp (List.mem_filter.mp hr).1).1, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, seen, s, hit⟩ := CNF.mem_vars.mp hx
      exact signedNames_mem.mp ((mem_shortWords.mp (List.mem_filter.mp seen).1).2 hit)
    · intro a
      constructor
      · intro good
        apply complete a
        intro xs small inside
        by_contra noModel
        let r : Clause Nat := xs.map fun x => (x, !a x)
        have word : r ∈ shortWords (signedNames names) k := by
          apply mem_shortWords.mpr
          refine ⟨by simpa [r] using small, ?_⟩
          intro l hl
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
          exact signedNames_mem.mpr (inside hx)
        have entails (b : Nat → Bool) (model : R b) : r.eval b = true := by
          apply Bool.eq_true_of_not_eq_false
          intro rejected
          exact noModel ⟨b, model, (exclude_eval xs a b).mp rejected⟩
        have member : r ∈ g := List.mem_filter.mpr ⟨word, decide_eq_true entails⟩
        have yes := (CNF.eval_eq_true_iff ..).mp good r member
        have no : r.eval a = false := (exclude_eval xs a a).mpr (fun _ _ => rfl)
        simp [no] at yes
      · intro model
        exact (CNF.eval_eq_true_iff ..).mpr fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2 a model

def visible (p : Input) : List Nat := p.1.distinctVars.filter (· != p.2)

theorem mem_visible {p : Input} {v : Nat} : v ∈ visible p ↔ v ∈ p.1.vars ∧ v ≠ p.2 := by
  simp [visible, CNF.mem_distinctVars]

def projects (p : Input) (a : Nat → Bool) : Bool :=
  (p.1.restrict p.2 false).eval a || (p.1.restrict p.2 true).eval a

theorem projects_iff (p : Input) (a : Nat → Bool) :
    projects p a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  simp only [projects, Bool.or_eq_true, CNF.eval_restrict, Bool.exists_bool]

theorem projects_congr {p : Input} {a b : Nat → Bool}
    (agree : ∀ v ∈ visible p, a v = b v) : projects p a = projects p b := by
  simp only [projects, CNF.eval_restrict]
  have side (value : Bool) :
      p.1.eval (Function.update a p.2 value) = p.1.eval (Function.update b p.2 value) := by
    apply CNF.eval_congr
    intro v hv
    by_cases same : v = p.2
    · simp [same]
    · simpa only [Function.update_of_ne same] using agree v (mem_visible.mpr ⟨hv, same⟩)
  rw [side false, side true]

def WidthThree (p : Input) : Prop := Representable 3 (visible p) (fun a => projects p a = true)

abbrev Certificate := Sample × List Sample

def checkAgreement (old candidate : Sample) (xs : List Nat) : Bool :=
  xs.all fun v => assignment old v == assignment candidate v

def check (q : Input × Certificate) : Bool :=
  let (p, hole, samples) := q
  let models := samples.filter (fun s => projects p (assignment s))
  !projects p (assignment hole) &&
    (shortWords (visible p) 3).all fun xs => models.any fun s => checkAgreement hole s xs

theorem check_sound {p : Input} {cert : Certificate} (passed : check (p, cert) = true) :
    ¬ WidthThree p := by
  obtain ⟨bad, covered⟩ := Bool.and_eq_true_iff.mp passed
  intro represented
  have good : projects p (assignment cert.1) = true := by
    apply (representable_iff ..).mp represented
    intro xs small inside
    have item := List.all_eq_true.mp covered xs (mem_shortWords.mpr ⟨small, inside⟩)
    obtain ⟨w, present, agrees⟩ := List.any_eq_true.mp item
    exact ⟨assignment w, (List.mem_filter.mp present).2,
      fun v hv => (beq_iff_eq.mp (List.all_eq_true.mp agrees v hv)).symm⟩
  simp [good] at bad

private theorem assignment_filter {names : List Nat} {v : Nat} (h : v ∈ names) (a : Nat → Bool) :
    assignment (names.filter a) v = a v := by
  apply Bool.eq_iff_iff.mpr
  simp [assignment, h]

theorem check_complete {p : Input} (missing : ¬ WidthThree p) :
    ∃ cert : Certificate, cert.1.length ≤ (visible p).length ∧
      cert.2.length ≤ (shortWords (visible p) 3).length ∧
      cert.1 ⊆ visible p ∧
      (∀ s ∈ cert.2, s.length ≤ (visible p).length ∧ s ⊆ visible p) ∧
      check (p, cert) = true := by
  classical
  have failure : ∃ a, Covered 3 (visible p) (fun b => projects p b = true) a ∧ projects p a ≠ true := by
    by_contra! all
    exact missing ((representable_iff ..).mpr all)
  obtain ⟨a, covered, bad⟩ := failure
  let ns := visible p
  let words := shortWords ns 3
  let hole := ns.filter a
  have extend (xs : {xs // xs ∈ words}) : ∃ b, projects p b = true ∧ ∀ v ∈ xs.val, b v = a v :=
    covered xs.val (mem_shortWords.mp xs.property).1 (mem_shortWords.mp xs.property).2
  let sample (xs : {xs // xs ∈ words}) := ns.filter (Classical.choose (extend xs))
  let witnesses := words.attach.map sample
  refine ⟨(hole, witnesses), List.length_filter_le .., by simp [witnesses, words, ns],
    fun _ hv => (List.mem_filter.mp hv).1, ?_, ?_⟩
  · intro s hs
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨List.length_filter_le .., fun _ hv => (List.mem_filter.mp hv).1⟩
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · rw [projects_congr (fun v hv => assignment_filter hv a)]
      cases value : projects p a <;> simp_all
    · apply List.all_eq_true.mpr
      intro xs hx
      let item : {xs // xs ∈ words} := ⟨xs, hx⟩
      let b := Classical.choose (extend item)
      have details := Classical.choose_spec (extend item)
      have allowed := (mem_shortWords.mp hx).2
      apply List.any_eq_true.mpr
      refine ⟨sample item, List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_attach ..), ?_⟩, ?_⟩
      · exact (projects_congr (fun v hv => assignment_filter hv b)).trans details.1
      · apply List.all_eq_true.mpr
        intro v hv
        apply beq_iff_eq.mpr
        rw [show assignment hole v = a v from assignment_filter (allowed hv) a,
          show assignment (sample item) v = b v from assignment_filter (allowed hv) b]
        exact (details.2 v hv).symm

theorem check_add_samples (p : Input) (cert : Certificate) (more : List Sample)
    (passed : check (p, cert) = true) : check (p, (cert.1, cert.2 ++ more)) = true := by
  obtain ⟨bad, covered⟩ := Bool.and_eq_true_iff.mp passed
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bad, List.all_eq_true.mpr fun xs hx => ?_⟩
  obtain ⟨w, hw, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered xs hx)
  obtain ⟨present, model⟩ := List.mem_filter.mp hw
  exact List.any_eq_true.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_append_left _ present, model⟩, same⟩

theorem phase_factored (p : Input) (a : Nat → Bool) (b : Bool) :
    (p.1.restrict p.2 b).eval a = ((BoundedPivot.outsideRows p).eval a && (BoundedPivot.phase p b).eval a) := by
  have outside : (BoundedPivot.outsideRows p).eval (Function.update a p.2 b) =
      (BoundedPivot.outsideRows p).eval a := by
    rw [← CNF.eval_restrict, CNF.restrict_eq_self_of_notMem_vars (BoundedPivot.outside_notMem p)]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, BoundedPivot.phase, CNF.eval_restrict, CNF.eval_restrict, ← outside]
  exact (PairProjection.eval_filter_split p.1 _ _).trans and_comm

theorem one_row_selector {p : Input} {r : Clause Nat} {b : Bool}
    (phase : BoundedPivot.phase p b = [r]) (a : Nat → Bool) :
    projects p a = (p.1.restrict p.2 (if r.eval a then b else !b)).eval a := by
  rw [projects, phase_factored p a false, phase_factored p a true, phase_factored]
  cases b <;> cases value : r.eval a <;>
    simp [value, phase, CNF.eval_cons] <;> tauto

theorem one_row_exact {p : Input} {r : Clause Nat} {b : Bool}
    (single : BoundedPivot.phase p b = [r]) (a : Nat → Bool) :
    CNF.eval a (BoundedPivot.outsideRows p ++ (BoundedPivot.phase p (!b)).map (r ++ ·)) = projects p a := by
  have disjoined : CNF.eval a ((BoundedPivot.phase p (!b)).map (r ++ ·)) =
      (r.eval a || (BoundedPivot.phase p (!b)).eval a) := by
    have same : PairProjection.disjoin [r] (BoundedPivot.phase p (!b)) =
        (BoundedPivot.phase p (!b)).map (r ++ ·) := by
      simp [PairProjection.disjoin, CrossingProjection.resolve]
    rw [Bool.eq_iff_iff]
    rw [← same, PairProjection.disjoin_eval]
    simp [CNF.eval_cons]
  rw [CNF.eval_append, disjoined, projects, phase_factored p a false, phase_factored p a true]
  cases b <;> cases (BoundedPivot.outsideRows p).eval a <;>
    simp [single, Bool.or_comm, CNF.eval_cons]

theorem word_count (ns : List Nat) :
    (shortWords ns 3).length = 1 + ns.length + ns.length^2 + ns.length^3 := by
  rw [ConsequenceClosure.length_shortWords_succ, ConsequenceClosure.length_shortWords_succ,
    ConsequenceClosure.length_shortWords_succ]
  simp only [shortWords, List.length_singleton]
  ring

end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.representable_iff
#print axioms CanonicalResidual.ProjectionWidth.check_sound
#print axioms CanonicalResidual.ProjectionWidth.check_complete
#print axioms CanonicalResidual.ProjectionWidth.one_row_selector
#print axioms CanonicalResidual.ProjectionWidth.one_row_exact
