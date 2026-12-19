import ResidualPhaseEnvelopesNative

/-! Follow an upper model to a single unresolved regional phase. -/
namespace CanonicalResidual.PhaseRefinement

open Cslib.Logic.PL Cslib.Complexity
open ParallelProjection (Presentation)
open PhaseEnvelopes (Task Binary tasks core samePhase block)

abbrev State := CNF Nat × List Task
abbrev Choice := Bool ⊕ Task

def localQuery (p : Presentation) (t : Task) : CNF Nat := DemandedPhases.innerPhase (p.1,t.1) t.2

structure Invariant (p : Presentation) (k : Nat) (s : State) : Prop where
  width : Binary s.1
  listed : ∀ t ∈ s.2, t ∈ tasks p
  exact : ∀ a, (ParallelProjection.project k p).eval a = true ↔ s.1.eval a = true ∧
    ∀ t ∈ s.2, samePhase t a → (localQuery p t).Satisfiable

def start (p : Presentation) : State := (core p,tasks p)

theorem start_invariant {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p)
    (width : Binary (core p)) : Invariant p k (start p) :=
  ⟨width,fun _ h => h,PhaseEnvelopes.project_phases valid⟩

def pendingTest (f : CNF Nat) (s : PhaseEnvelopes.State) (t : Task) : Bool :=
  PhaseEnvelopes.compatible s t && (PhaseEnvelopes.localAnswer f t).isNone

def prepare (p : Presentation) : State :=
  let upper := PhaseEnvelopes.run p
  (upper.1,(tasks p).filter (pendingTest p.1 upper))

theorem prepare_invariant {p : Presentation} {k : Nat} (valid : ParallelProjection.Valid k p)
    (width : Binary (core p)) : Invariant p k (prepare p) := by
  have upperWidth := (PhaseEnvelopes.fold_binary p.1 (core p,[]) (tasks p) ⟨width,by simp [Binary]⟩).1
  refine ⟨upperWidth,fun t listed => (List.mem_filter.mp listed).1,fun a => ?_⟩
  have upper := (PhaseEnvelopes.run_iff valid width a).1
  have original := PhaseEnvelopes.project_phases valid a
  constructor
  · intro accepted
    obtain ⟨outer,all⟩ := original.mp accepted
    refine ⟨(PhaseEnvelopes.sound_envelopes valid width a).2 accepted,fun t ht => all t (List.mem_filter.mp ht).1⟩
  · rintro ⟨feasible,remaining⟩
    obtain ⟨outer,noReject⟩ := upper.mp feasible
    apply original.mpr
    refine ⟨outer,fun t listed phase => ?_⟩
    cases report : PhaseEnvelopes.localAnswer p.1 t with
    | none =>
      have pass : PhaseEnvelopes.compatible (PhaseEnvelopes.run p) t = true := by
        apply Bool.eq_true_of_not_eq_false
        intro declined
        have distinct := (valid.allowed t.1 (PhaseEnvelopes.task_mem.mp listed)).1
        exact (PhaseEnvelopes.skipped_entails_block upperWidth distinct declined feasible) phase
      have member : t ∈ (prepare p).2 := List.mem_filter.mpr ⟨listed,by simp [pendingTest,pass,report]⟩
      exact remaining t member phase
    | some b =>
      cases b
      · exact False.elim (noReject t listed report phase)
      · exact (DemandedPhases.finishUnits_sound report).mp rfl

def selected (f : CNF Nat) (t : Task) : Bool :=
  (TwoSAT.assignment f t.1.1.1,TwoSAT.assignment f t.1.1.2) == t.2

theorem selected_iff (f : CNF Nat) (t : Task) : selected f t = true ↔ samePhase t (TwoSAT.assignment f) :=
  beq_iff_eq

def next (s : State) : Choice :=
  if TwoSAT.solve s.1 then (s.2.find? (selected s.1)).elim (.inl true) Sum.inr
  else .inl false

theorem next_queries_pending {s : State} {t : Task} (h : next s = .inr t) : t ∈ s.2 := by
  by_cases yes : TwoSAT.solve s.1 = true
  · cases query : s.2.find? (selected s.1) with
    | none => simp [next,yes,query] at h
    | some q =>
      have same : q = t := by simpa [next,yes,query] using h
      exact same ▸ List.mem_of_find?_eq_some query
  · simp [next,yes] at h

theorem next_query_model {s : State} {t : Task} (h : next s = .inr t) :
    s.1.eval (TwoSAT.assignment s.1) = true ∧ samePhase t (TwoSAT.assignment s.1) := by
  by_cases yes : TwoSAT.solve s.1 = true
  · cases query : s.2.find? (selected s.1) with
    | none => simp [next,yes,query] at h
    | some q =>
      have same : q = t := by simpa [next,yes,query] using h
      subst q
      exact ⟨TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem _).mp yes),
        (selected_iff _ _).mp (List.find?_some query)⟩
  · simp [next,yes] at h

theorem next_answer_sound {p : Presentation} {k : Nat} {s : State} {b : Bool}
    (valid : ParallelProjection.Valid k p) (invariant : Invariant p k s) (reported : next s = .inl b) :
    b = true ↔ p.1.Satisfiable := by
  by_cases yes : TwoSAT.solve s.1 = true
  · cases query : s.2.find? (selected s.1) with
    | none =>
      have bit : b = true := by simpa [next,yes,query,eq_comm] using reported
      let a := TwoSAT.assignment s.1
      have sat : s.1.eval a = true := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem _).mp yes)
      have exactModel := (invariant.exact a).mpr ⟨sat,fun t ht phase => ?_⟩
      · obtain ⟨w,_,accepts⟩ := (ParallelProjection.project_exact valid a).mp exactModel
        exact ⟨fun _ => ⟨w,accepts⟩,fun _ => bit⟩
      · have ruledOut := List.find?_eq_none.mp query t ht
        have chosen := (selected_iff _ _).mpr phase
        simp [chosen] at ruledOut
    | some t => simp [next,yes,query] at reported
  · have bit : b = false := by simpa [next,yes,eq_comm] using reported
    have nope : ¬ p.1.Satisfiable := by
      rintro ⟨a,model⟩
      have projection := (ParallelProjection.project_exact valid a).mpr ⟨a,fun _ _ => rfl,model⟩
      exact yes ((PhaseEnvelopes.twoSAT_correct invariant.width).mpr ⟨a,((invariant.exact a).mp projection).1⟩)
    simp [bit,nope]

def refine (s : State) (t : Task) (answer : Bool) : State :=
  (if answer then s.1 else block t :: s.1,s.2.filter (· != t))

theorem refine_pending {s : State} {t other : Task} (answer : Bool) :
    other ∈ (refine s t answer).2 ↔ other ∈ s.2 ∧ other ≠ t := by
  simp [refine]

theorem refine_reduces {s : State} {t : Task} (listed : t ∈ s.2) (answer : Bool) :
    (refine s t answer).2.length < s.2.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨t,listed,by simp⟩

theorem refine_upper {s : State} {t : Task} (answer : Bool) (a : Nat → Bool) :
    (refine s t answer).1.eval a = true ↔ s.1.eval a = true ∧ (answer = false → ¬ samePhase t a) := by
  cases answer <;> simp [refine,CNF.eval_cons,PhaseEnvelopes.block_holds,and_comm]

def certified (s : State) : CNF Nat := s.1 ++ s.2.map block

theorem certified_iff (s : State) (a : Nat → Bool) :
    (certified s).eval a = true ↔ s.1.eval a = true ∧ ∀ t ∈ s.2, ¬ samePhase t a := by
  simp [certified,CNF.eval_append,CNF.eval_map_eq_true_iff,PhaseEnvelopes.block_holds]

theorem refine_keeps_certified {s : State} {t : Task} (present : t ∈ s.2) (answer : Bool)
    {a : Nat → Bool} (ok : (certified s).eval a = true) : (certified (refine s t answer)).eval a = true := by
  obtain ⟨old,avoids⟩ := (certified_iff s a).mp ok
  exact (certified_iff _ a).mpr ⟨(refine_upper answer a).mpr ⟨old,fun _ => avoids t present⟩,
    fun other h => avoids other ((refine_pending answer).mp h).1⟩

theorem reject_same_certified (s : State) (t : Task) (present : t ∈ s.2) (a : Nat → Bool) :
    (certified (refine s t false)).eval a = (certified s).eval a := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,refine_keeps_certified present false⟩
  intro refined
  obtain ⟨upper,others⟩ := (certified_iff _ a).mp refined
  obtain ⟨old,blocked⟩ := (refine_upper false a).mp upper
  refine (certified_iff s a).mpr ⟨old,fun other h => ?_⟩
  by_cases equal : other = t
  · subst other
    exact blocked rfl
  · exact others other ((refine_pending false).mpr ⟨h,equal⟩)

theorem rejected_model_removed {s : State} {t : Task} (choice : next s = .inr t) :
    (refine s t false).1.eval (TwoSAT.assignment s.1) = false := by
  apply Bool.eq_false_iff.mpr
  intro retained
  exact ((refine_upper false _).mp retained).2 rfl (next_query_model choice).2

theorem refine_invariant {p : Presentation} {k : Nat} {s : State} {t : Task} {answer : Bool}
    (invariant : Invariant p k s) (listed : t ∈ s.2)
    (known : answer = true ↔ (localQuery p t).Satisfiable) : Invariant p k (refine s t answer) := by
  refine ⟨?_,fun q h => invariant.listed q ((refine_pending answer).mp h).1,fun a => ?_⟩
  · cases answer
    · intro r present
      rcases List.mem_cons.mp present with rfl | old
      · exact le_rfl
      · exact invariant.width r old
    · exact invariant.width
  · rw [invariant.exact,refine_upper]
    constructor
    · rintro ⟨outer,all⟩
      refine ⟨⟨outer,fun rejects phase => ?_⟩,fun q h => all q ((refine_pending answer).mp h).1⟩
      have accepts := known.mpr (all t listed phase)
      simp [rejects] at accepts
    · rintro ⟨⟨outer,no⟩,remaining⟩
      refine ⟨outer,fun q h phase => ?_⟩
      by_cases eq : q = t
      · subst q
        cases answer
        · exact False.elim (no rfl phase)
        · exact known.mp rfl
      · exact remaining q ((refine_pending answer).mpr ⟨h,eq⟩) phase

def step (ask : CNF Nat → Bool) (p : Presentation) (s : State) : State :=
  match next s with
  | .inl _ => s
  | .inr t => refine s t (ask (localQuery p t))

def execute (ask : CNF Nat → Bool) (p : Presentation) : State :=
  (step ask p)^[(tasks p).length] (prepare p)

def solveWith (ask : CNF Nat → Bool) (p : Presentation) : Option Bool :=
  if ParallelProjection.openLayout p && (core p).all (fun r => decide (r.length ≤ 2)) then
    match next (execute ask p) with
    | .inl b => some b
    | .inr _ => none
  else none

theorem step_pending_subset (ask : CNF Nat → Bool) (p : Presentation) (s : State) :
    (step ask p s).2 ⊆ s.2 := by
  intro t ht
  cases h : next s with
  | inl b => simpa only [step,h] using ht
  | inr q =>
    rw [step,h] at ht
    exact (refine_pending _ |>.mp ht).1

theorem never_queried_again {s : State} {t : Task} (choice : next s = .inr t)
    (ask : CNF Nat → Bool) (p : Presentation) (fuel : Nat) :
    next ((step ask p)^[fuel] (step ask p s)) ≠ .inr t := by
  have absent : t ∉ (step ask p s).2 := by simp [step,choice,refine_pending]
  have later (n : Nat) : ((step ask p)^[n] (step ask p s)).2 ⊆ (step ask p s).2 := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => ih (step_pending_subset ask p _ h)
  exact fun report => absent (later fuel (next_queries_pending report))

theorem step_invariant {ask : CNF Nat → Bool} {p : Presentation} {s : State} {k : Nat}
    (invariant : Invariant p k s)
    (correct : ∀ t ∈ tasks p, ask (localQuery p t) = true ↔ (localQuery p t).Satisfiable) :
    Invariant p k (step ask p s) := by
  cases h : next s with
  | inl b => simpa only [step,h] using invariant
  | inr t =>
    have pending := next_queries_pending h
    simpa only [step,h] using refine_invariant invariant pending (correct t (invariant.listed t pending))

theorem iterate_answers {ask : CNF Nat → Bool} {p : Presentation} {s : State} {k fuel : Nat}
    (valid : ParallelProjection.Valid k p) (invariant : Invariant p k s) (enough : s.2.length ≤ fuel)
    (correct : ∀ t ∈ tasks p, ask (localQuery p t) = true ↔ (localQuery p t).Satisfiable) :
    ∃ b, next ((step ask p)^[fuel] s) = .inl b ∧ (b = true ↔ p.1.Satisfiable) := by
  induction fuel generalizing s with
  | zero =>
    cases h : next s with
    | inl b => exact ⟨b,h,next_answer_sound valid invariant h⟩
    | inr t =>
      have size := List.length_pos_of_mem (next_queries_pending h)
      omega
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases h : next s with
    | inl b =>
      have stays (n : Nat) : (step ask p)^[n] s = s := by
        induction n with
        | zero => rfl
        | succ n ih' => rw [Function.iterate_succ_apply,show step ask p s = s by simp [step,h],ih']
      have fixed : step ask p s = s := by simp [step,h]
      exact ⟨b,by rw [fixed,stays,h],next_answer_sound valid invariant h⟩
    | inr t =>
      have reduced := refine_reduces (next_queries_pending h) (ask (localQuery p t))
      have length : (step ask p s).2.length < s.2.length := by simpa only [step,h] using reduced
      exact ih (step_invariant invariant correct) (by omega)

theorem solveWith_exact {ask : CNF Nat → Bool} {p : Presentation}
    (layout : ParallelProjection.openLayout p = true) (width : Binary (core p))
    (correct : ∀ t ∈ tasks p, ask (localQuery p t) = true ↔ (localQuery p t).Satisfiable) :
    ∃ b, solveWith ask p = some b ∧ (b = true ↔ p.1.Satisfiable) := by
  have valid := (ParallelProjection.openLayout_iff p).mp layout
  have within : (prepare p).2.length ≤ (tasks p).length := List.length_filter_le ..
  obtain ⟨b,known,exactAnswer⟩ := iterate_answers valid (prepare_invariant valid width) within correct
  have binary : (core p).all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  exact ⟨b,by simp [solveWith,layout,binary,execute,known],exactAnswer⟩

end CanonicalResidual.PhaseRefinement

#print axioms CanonicalResidual.PhaseRefinement.prepare_invariant
#print axioms CanonicalResidual.PhaseRefinement.next_query_model
#print axioms CanonicalResidual.PhaseRefinement.refine_invariant
#print axioms CanonicalResidual.PhaseRefinement.rejected_model_removed
#print axioms CanonicalResidual.PhaseRefinement.never_queried_again
#print axioms CanonicalResidual.PhaseRefinement.solveWith_exact
