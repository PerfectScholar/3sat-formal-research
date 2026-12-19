import ResidualBinaryLookaheadNative

/-! Parallel pure-literal elimination with reconstruction on visible names. -/
namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL Cslib.Complexity

def occurs (f : CNF Nat) (l : Literal Nat) : Bool := f.any fun r => r.contains l

theorem occurs_iff (f : CNF Nat) (l : Literal Nat) :
    occurs f l = true ↔ ∃ r ∈ f, l ∈ r := by
  simp [occurs,List.any_eq_true]

def keep (f : CNF Nat) (r : Clause Nat) : Bool :=
  r.all fun l => occurs f (l.1,!l.2)

def sweep (f : CNF Nat) : CNF Nat := f.filter (keep f)

theorem sweep_sublist (f : CNF Nat) : (sweep f).Sublist f := List.filter_sublist

def repair (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if occurs f (v,false) then
    if occurs f (v,true) then a v else false
  else true

private theorem repair_agrees_lit {f : CNF Nat} {r : Clause Nat} (hr : r ∈ sweep f)
    (a : Nat → Bool) {l : Literal Nat} (hl : l ∈ r) : repair f a l.1 = a l.1 := by
  have held := List.mem_filter.mp hr
  have here := (occurs_iff f l).mpr ⟨r,held.1,hl⟩
  have across := List.all_eq_true.mp held.2 l hl
  rcases l with ⟨v,b⟩
  cases b
  · change occurs f (v,true) = true at across
    simp [repair,here,across]
  · change occurs f (v,false) = true at across
    simp [repair,here,across]

theorem repair_agrees {f : CNF Nat} (a : Nat → Bool) {v : Nat} (live : v ∈ (sweep f).vars) :
    repair f a v = a v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  exact repair_agrees_lit hr a hl

private theorem repair_pure (f : CNF Nat) (a : Nat → Bool) (l : Literal Nat)
    (here : occurs f l = true) (alone : occurs f (l.1,!l.2) = false) :
    repair f a l.1 = l.2 := by
  rcases l with ⟨v,b⟩
  cases b
  · change occurs f (v,true) = false at alone
    simp [repair,here,alone]
  · change occurs f (v,false) = false at alone
    simp [repair,alone]

theorem lift_subformula {f g : CNF Nat} (subset : g ⊆ f) {a : Nat → Bool}
    (model : (show CNF Nat from g.filter (keep f)).eval a = true) : g.eval (repair f a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  cases kept : keep f r
  · have missing : ∃ l ∈ r, occurs f (l.1,!l.2) = false := by
      classical
      by_contra no
      have all : keep f r = true := List.all_eq_true.mpr (by
        intro l hl
        cases h : occurs f (l.1,!l.2)
        · exact (no ⟨l,hl,h⟩).elim
        · rfl)
      simp [kept] at all
    obtain ⟨l,hl,no⟩ := missing
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,hl,repair_pure f a l ((occurs_iff ..).mpr ⟨r,subset hr,hl⟩) no⟩
  · have included : r ∈ sweep f := List.mem_filter.mpr ⟨subset hr,kept⟩
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨hr,kept⟩))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(repair_agrees_lit included a hl).trans hit⟩

theorem lift_model {f : CNF Nat} {a : Nat → Bool} (model : (sweep f).eval a = true) :
    f.eval (repair f a) = true :=
  lift_subformula (fun _ h => h) model

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨repair f a,lift_model yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r ((sweep_sublist f).subset hr)⟩

def BothSigns (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ b : Bool, ∃ r ∈ f, (v,b) ∈ r

theorem sweep_of_both {f : CNF Nat} (both : BothSigns f) : sweep f = f := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro l hl
  exact (occurs_iff ..).mpr (both l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩) (!l.2))

theorem both_of_sweep_eq {f : CNF Nat} (same : sweep f = f) : BothSigns f := by
  intro v used b
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  have survives : r ∈ sweep f := by rwa [same]
  have kept : keep f r = true := (List.mem_filter.mp survives).2
  cases s <;> cases b
  · exact ⟨r,hr,hl⟩
  · have holds := List.all_eq_true.mp kept _ hl
    exact (occurs_iff f (v,true)).mp holds
  · have holds := List.all_eq_true.mp kept _ hl
    exact (occurs_iff f (v,false)).mp holds
  · exact ⟨r,hr,hl⟩

def prepare (f : CNF Nat) : CNF Nat := sweep^[f.length+1] f

private theorem iterate_unchanged {f : CNF Nat} (same : sweep f = f) (n : Nat) :
    sweep^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, same]

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.length < n) :
    sweep (sweep^[n] f) = sweep^[n] f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases same : sweep f = f
    · rw [iterate_unchanged same]
      exact same
    · have list := sweep_sublist f
      have shorter : (sweep f).length < f.length :=
        lt_of_le_of_ne list.length_le (fun eq => same (list.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem prepare_both (f : CNF Nat) : BothSigns (prepare f) :=
  both_of_sweep_eq (fixed_after _ _ (Nat.lt_succ_self _))

theorem prepare_of_both {f : CNF Nat} (both : BothSigns f) : prepare f = f :=
  iterate_unchanged (sweep_of_both both) _

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have invariant (n : Nat) : (sweep^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (sweep_sat _).trans ih
  exact invariant _

theorem prepare_sublist (f : CNF Nat) : (prepare f).Sublist f := by
  have invariant (n : Nat) : (sweep^[n] f).Sublist f := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (sweep_sublist _).trans ih
  exact invariant _

def decideWithPure (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then BinaryLookahead.decideWithLookahead k cap (prepare f) else false

theorem decideWithPure_correct (k cap : Nat) (f : CNF Nat) :
    decideWithPure k cap f = true ↔ f ∈ ThreeSAT := by
  have shape : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  cases h : BinaryLookahead.widthTest f
  · have no : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← shape,h]; decide
    simp [decideWithPure,h,ThreeSAT,no]
  · have width := shape.mp h
    have retains : ∀ r ∈ prepare f, r.length ≤ 3 := fun r hr => width r ((prepare_sublist f).subset hr)
    simp only [decideWithPure,h,ite_true,BinaryLookahead.decideWithLookahead_correct]
    exact (and_iff_right retains).trans ((prepare_sat f).trans (and_iff_right width).symm)

end CanonicalResidual.PureSweep

#print axioms CanonicalResidual.PureSweep.decideWithPure_correct
#print axioms CanonicalResidual.PureSweep.prepare_both
