import ResidualBinaryBankScopedDenialDecision

/-! Each pivot keeps a fixed table of conditioned exterior formulas. Newly
proved short consequences are shared across its candidate checks. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback

open Cslib.Logic.PL Cslib.Complexity
open BoundedInputResolution (opposite)
open PairProjection (Input outsideRows)
open PinSummary.ClauseHull.Formula (unitPins eval_unitPins)

set_option maxHeartbeats 1000000
set_option maxRecDepth 12500

abbrev Query := Clause Nat × CNF Nat
abbrev State := List (Query × Bool)

def denialPins (q : Clause Nat) : CNF Nat := unitPins (q.map opposite)

def prepare (entries : List Entry) (ends : Nat × Nat) : State :=
  entries.map fun e => ((e.1, visibleCore e.2 ends ++ denialPins e.1),false)

def facts (s : State) : CNF Nat := (s.filter Prod.snd).map fun e => e.1.1

def blocked (known : CNF Nat) (q : Query) : Bool := !TwoSAT.solve (q.2 ++ known)

def mark (test : Query → Bool) (s : State) : State :=
  s.map fun e => (e.1,e.2 || test e.1)

def step (s : State) : State := mark (blocked (facts s)) s

def pending (s : State) : Nat := (s.filter fun e => !e.2).length

def close (s : State) : State := step^[s.length] s

def learned (entries : List Entry) (ends : Nat × Nat) : CNF Nat := facts (close (prepare entries ends))

theorem denialPins_exact (q : Clause Nat) (a : Nat → Bool) :
    (denialPins q).eval a = true ↔ q.eval a = false := by
  rw [denialPins,eval_unitPins,Clause.eval_eq_false_iff]
  constructor
  · intro fits l hl
    have value := fits (opposite l) (List.mem_map_of_mem hl)
    exact value
  · intro no l hl
    obtain ⟨k,used,rfl⟩ := List.mem_map.mp hl
    exact no k used

theorem denialPins_width (q : Clause Nat) : ∀ r ∈ denialPins q,r.length ≤ 2 := by
  intro r used
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
  simp

theorem blocked_exact {known : CNF Nat} {q : Query}
    (width : ∀ r ∈ q.2 ++ known,r.length ≤ 2) :
    blocked known q = true ↔ ¬(q.2 ++ known).Satisfiable := by
  have exactSat := (TwoSAT.solve_eq_true_iff (q.2 ++ known)).trans (and_iff_right width)
  simp only [blocked,Bool.not_eq_true',Bool.eq_false_iff,Ne,exactSat]

theorem facts_exact {s : State} {q : Clause Nat} :
    q ∈ facts s ↔ ∃ core, ((q,core),true) ∈ s := by
  unfold facts
  constructor
  · intro used
    obtain ⟨⟨⟨k,core⟩,b⟩,present,equal⟩ := List.mem_map.mp used
    obtain ⟨listed,yes⟩ := List.mem_filter.mp present
    change k = q at equal
    change b = true at yes
    subst k b
    exact ⟨core,listed⟩
  · rintro ⟨core,listed⟩
    exact List.mem_map.mpr ⟨((q,core),true),List.mem_filter.mpr ⟨listed,rfl⟩,rfl⟩

theorem mark_keys (test : Query → Bool) (s : State) :
    (mark test s).map Prod.fst = s.map Prod.fst := by
  simp [mark,List.map_map,Function.comp_def]

theorem round_keys (s : State) (n : Nat) :
    (step^[n] s).map Prod.fst = s.map Prod.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step,mark_keys,ih]

theorem facts_step {s : State} {q : Clause Nat} :
    q ∈ facts (step s) ↔ q ∈ facts s ∨ ∃ c, (q,c) ∈ s.map Prod.fst ∧ blocked (facts s) (q,c) = true := by
  constructor
  · intro hit
    obtain ⟨c,used⟩ := facts_exact.mp hit
    obtain ⟨e,listed,same⟩ := List.mem_map.mp used
    obtain ⟨key,yes⟩ := Prod.mk.inj same
    change e.1 = (q,c) at key
    change e.2 || blocked (facts s) e.1 = true at yes
    rcases Bool.or_eq_true_iff.mp yes with active | fresh
    · have identity : e = ((q,c),true) := Prod.ext key active
      exact Or.inl (facts_exact.mpr ⟨c,identity ▸ listed⟩)
    · exact Or.inr ⟨c,by simpa only [key] using List.mem_map_of_mem (f := Prod.fst) listed,key ▸ fresh⟩
  · rintro (old | ⟨c,used,yes⟩)
    · obtain ⟨c,listed⟩ := facts_exact.mp old
      exact facts_exact.mpr ⟨c,List.mem_map.mpr ⟨((q,c),true),listed,rfl⟩⟩
    · obtain ⟨⟨k,b⟩,listed,equal⟩ := List.mem_map.mp used
      change k = (q,c) at equal
      subst k
      exact facts_exact.mpr ⟨c,List.mem_map.mpr ⟨((q,c),b),listed,by simp [yes]⟩⟩

theorem facts_round_mono (s : State) (n : Nat) : facts s ⊆ facts (step^[n] s) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    exact facts_step.mpr (Or.inl (ih hq))

private theorem mark_pending_le (test : Query → Bool) (s : State) :
    pending (mark test s) ≤ pending s := by
  induction s with
  | nil => exact le_rfl
  | cons e tail ih =>
    rcases e with ⟨q,b⟩
    cases b <;> cases checked : test q <;> simp [mark,pending,checked] at ih ⊢ <;> omega

private theorem mark_eq_of_pending (test : Query → Bool) (s : State)
    (same : pending (mark test s) = pending s) : mark test s = s := by
  induction s with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨q,b⟩
    have bound := mark_pending_le test tail
    cases b <;> cases checked : test q <;>
      simp [mark,pending,checked] at same bound ⊢ <;> first | exact ih same | omega

theorem step_decreases {s : State} (changed : step s ≠ s) : pending (step s) < pending s :=
  lt_of_le_of_ne (mark_pending_le (blocked (facts s)) s) (fun same =>
    changed (mark_eq_of_pending (blocked (facts s)) s same))

private theorem fixed_after (s : State) (n : Nat) (enough : pending s ≤ n) :
    step (step^[n] s) = step^[n] s := by
  induction n generalizing s with
  | zero =>
    change step s = s
    by_contra changed
    have drop := step_decreases changed
    omega
  | succ n ih =>
    by_cases fixed : step s = s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih (step s) (by have drop := step_decreases fixed; omega)

theorem close_fixed (s : State) : step (close s) = close s :=
  fixed_after s s.length (List.length_filter_le ..)

theorem close_complete {s : State} {qr : Query} (used : qr ∈ s.map Prod.fst)
    (denied : blocked (facts (close s)) qr = true) : qr.1 ∈ facts (close s) := by
  have keys : qr ∈ (close s).map Prod.fst := (round_keys s s.length).symm ▸ used
  have markNext : qr.1 ∈ facts (step (close s)) := facts_step.mpr (Or.inr ⟨qr.2,keys,denied⟩)
  rwa [close_fixed] at markNext

theorem prepared_exact {p : Input} {qr : Query} :
    qr ∈ (prepare (cache p.1) p.2).map Prod.fst ↔
    qr.1 ∈ tests p.1 ∧ qr.2 = directCore qr.1 p ++ denialPins qr.1 := by
  rcases qr with ⟨q,c⟩
  simp only [prepare,cache,List.map_map,Function.comp_def,List.mem_map]
  constructor
  · rintro ⟨test,used,equal⟩
    obtain ⟨h,body⟩ := Prod.mk.inj equal
    change test = q at h
    subst test
    exact ⟨used,body.symm.trans (by rw [visibleCore_exact])⟩
  · rintro ⟨used,rfl⟩
    exact ⟨q,used,by simp [visibleCore_exact]⟩

theorem round_facts_width (p : Input) (n : Nat) :
    ∀ r ∈ facts (step^[n] (prepare (cache p.1) p.2)),r.length ≤ 2 := by
  intro r used
  obtain ⟨c,listed⟩ := facts_exact.mp used
  have key := List.mem_map_of_mem (f := Prod.fst) listed
  rw [round_keys] at key
  exact (tests_exact.mp (prepared_exact.mp key).1).1

theorem learned_width (p : Input) : ∀ r ∈ learned (cache p.1) p.2,r.length ≤ 2 :=
  round_facts_width p _

theorem conditioned_width (p : Input) (q : Clause Nat) {b : CNF Nat}
    (thin : ∀ r ∈ b,r.length ≤ 2) : ∀ r ∈ (directCore q p ++ denialPins q) ++ b,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with premise | fact
  · exact (List.mem_append.mp premise).elim (directCore_width q p r) (denialPins_width q r)
  · exact thin r fact

theorem next_learns {p : Input} {q : Clause Nat} {evidence : CNF Nat} (n : Nat)
    (guard : q ∈ tests p.1) (available : evidence ⊆ facts (step^[n] (prepare (cache p.1) p.2)))
    (unsat : ¬((directCore q p ++ denialPins q) ++ evidence).Satisfiable) :
    q ∈ facts (step (step^[n] (prepare (cache p.1) p.2))) := by
  let c := directCore q p ++ denialPins q
  have listed : (q,c) ∈ (step^[n] (prepare (cache p.1) p.2)).map Prod.fst := by
    rw [round_keys]
    exact prepared_exact.mpr ⟨guard,rfl⟩
  apply facts_step.mpr (Or.inr ⟨c,listed,?_⟩)
  apply (blocked_exact (conditioned_width p q (round_facts_width p n))).mpr
  rintro ⟨a,yes⟩
  rw [CNF.eval_append,Bool.and_eq_true] at yes
  apply unsat ⟨a,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true]
  exact ⟨yes.1,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes.2 r (available hr)⟩

theorem round_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) (n : Nat) :
    (facts (step^[n] (prepare (cache p.1) p.2))).eval a = true := by
  induction n with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q h
    obtain ⟨c,used⟩ := facts_exact.mp h
    simp [prepare] at used
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    rcases facts_step.mp used with old | ⟨c,listed,impossible⟩
    · exact (CNF.eval_eq_true_iff ..).mp ih q old
    · rw [round_keys] at listed
      have body := (prepared_exact (p := p).mp listed).2
      change c = directCore q p ++ denialPins q at body
      subst c
      have width := conditioned_width p q (round_facts_width p n)
      have unsat := (blocked_exact width).mp impossible
      cases ans : q.eval a
      · apply (unsat ⟨a,?_⟩).elim
        simp only [CNF.eval_append,Bool.and_eq_true]
        exact ⟨⟨directCore_model ans outer,(denialPins_exact q a).mpr ans⟩,ih⟩
      · rfl

theorem learned_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) :
    (learned (cache p.1) p.2).eval a = true := round_sound outer _

theorem first_round_covers {p : Input} :
    frame (cache p.1) p.2 ⊆ facts (step (prepare (cache p.1) p.2)) := by
  intro q old
  obtain ⟨used,unsat⟩ := frame_exact.mp old
  let c := directCore q p ++ denialPins q
  have listed : (q,c) ∈ (prepare (cache p.1) p.2).map Prod.fst := prepared_exact.mpr ⟨used,rfl⟩
  apply facts_step.mpr (Or.inr ⟨c,listed,?_⟩)
  have width := conditioned_width p q (round_facts_width p 0)
  apply (blocked_exact width).mpr
  rintro ⟨a,holds⟩
  simp only [c,CNF.eval_append,Bool.and_eq_true] at holds
  exact unsat ⟨a,holds.1.1⟩

theorem learned_covers {p : Input} : frame (cache p.1) p.2 ⊆ learned (cache p.1) p.2 := by
  intro q old
  obtain ⟨used,unsat⟩ := frame_exact.mp old
  let c := directCore q p ++ denialPins q
  have listed : (q,c) ∈ (prepare (cache p.1) p.2).map Prod.fst := prepared_exact.mpr ⟨used,rfl⟩
  apply close_complete listed
  apply (blocked_exact (conditioned_width p q (learned_width p))).mpr
  rintro ⟨a,yes⟩
  simp only [c,CNF.eval_append,Bool.and_eq_true] at yes
  exact unsat ⟨a,yes.1.1⟩

def ClosedUnderDenial (p : Input) (b : CNF Nat) : Prop :=
  ∀ q ∈ tests p.1, ¬ ((directCore q p ++ denialPins q) ++ b).Satisfiable → q ∈ b

theorem learned_closed (p : Input) : ClosedUnderDenial p (learned (cache p.1) p.2) := by
  intro q guarded rejected
  let c := directCore q p ++ denialPins q
  have target : (q,c) ∈ (prepare (cache p.1) p.2).map Prod.fst := prepared_exact.mpr ⟨guarded,rfl⟩
  apply close_complete target
  exact (blocked_exact (conditioned_width p q (learned_width p))).mpr rejected

theorem learned_least {p : Input} {b : CNF Nat} (closed : ClosedUnderDenial p b) : learned (cache p.1) p.2 ⊆ b := by
  have included (n : Nat) : facts (step^[n] (prepare (cache p.1) p.2)) ⊆ b := by
    induction n with
    | zero =>
      intro q used
      obtain ⟨c,seen⟩ := facts_exact.mp used
      simp [prepare] at seen
    | succ n ih =>
      intro q used
      rw [Function.iterate_succ_apply'] at used
      rcases facts_step.mp used with retained | ⟨c,listed,denied⟩
      · exact ih retained
      · rw [round_keys] at listed
        obtain ⟨candidate,body⟩ := prepared_exact (p := p) |>.mp listed
        change c = directCore q p ++ denialPins q at body
        subst c
        have impossible := (blocked_exact (conditioned_width p q (round_facts_width p n))).mp denied
        apply closed q candidate
        rintro ⟨a,model⟩
        rw [CNF.eval_append,Bool.and_eq_true] at model
        apply impossible ⟨a,?_⟩
        rw [CNF.eval_append,Bool.and_eq_true]
        exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model.2 r (ih hr)⟩
  exact included _

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback
