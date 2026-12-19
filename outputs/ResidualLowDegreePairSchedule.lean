import ResidualLowDegreePair

namespace CanonicalResidual.LowDegreePair

open Cslib.Logic.PL
open TwoTerminal (Names Region reduceAt)

def pairStep (f : CNF Nat) : CNF Nat :=
  (first f).elim f (fun q => reduceAt 2 f q.1 q.2)

def step (f : CNF Nat) : CNF Nat :=
  match LowDegreeProjection.pick f with
  | some _ => LowDegreeProjection.step f
  | none => pairStep f

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases single : LowDegreeProjection.pick f with
  | some v => simpa only [step,single] using LowDegreeProjection.step_sat f
  | none =>
    cases pair : first f with
    | none => simp [step,single,pairStep,pair]
    | some q =>
      simpa only [step,single,pairStep,pair,Option.elim_some] using TwoTerminal.reduceAt_sat (first_spec pair).1

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  cases single : LowDegreeProjection.pick f with
  | some v => simpa only [step,single] using LowDegreeProjection.step_vars f
  | none =>
    cases pair : first f with
    | none => intro v h; simpa [step,single,pairStep,pair] using h
    | some q =>
      obtain ⟨ok,left,right⟩ := first_spec pair
      intro v hv
      exact (TwoTerminal.reduce_vars ok left right v (by simpa [step,single,pairStep,pair] using hv)).1

theorem step_shape (f : CNF Nat) : ∃ retained added : CNF Nat,
    step f = retained ++ added ∧ retained.Sublist f ∧ added.length ≤ 4 ∧
      ∀ r ∈ added, r.length ≤ 2 := by
  cases single : LowDegreeProjection.pick f with
  | some v =>
    refine ⟨TwoTerminal.outsideRows f [v],LowDegreeProjection.summary (f,v),?_,List.filter_sublist,
      LowDegreeProjection.summary_count _,?_⟩
    · simp [step,LowDegreeProjection.step,single,LowDegreeProjection.eliminate]
    · exact fun _ h => (LowDegreeProjection.summary_row h).1
  | none =>
    cases pair : first f with
    | none => exact ⟨f,[],by simp [step,single,pairStep,pair],List.Sublist.refl _,by simp,by simp⟩
    | some q =>
      refine ⟨TwoTerminal.outsideRows f q.2,TwoTerminal.summary 2 f q.1 q.2,?_,List.filter_sublist,
        TwoTerminal.summary_length ..,?_⟩
      · simp [step,single,pairStep,pair,reduceAt]
      · intro r hr
        obtain ⟨p,rfl⟩ := TwoTerminal.summary_row hr
        exact le_rfl

theorem step_wide {f : CNF Nat} {r : Clause Nat} (used : r ∈ step f) (wide : 2 < r.length) :
    r ∈ f := by
  obtain ⟨retained,added,eq,sub,_,short⟩ := step_shape f
  rw [eq] at used
  exact (List.mem_append.mp used).elim (fun h => sub.subset h) (fun h => (not_le_of_gt wide (short r h)).elim)

private theorem step_of_stopped {f : CNF Nat} (single : LowDegreeProjection.pick f = none)
    (pair : first f = none) : step f = f := by simp [step,single,pairStep,pair]

theorem step_decreases {f : CNF Nat}
    (canMove : ¬ (LowDegreeProjection.pick f = none ∧ first f = none)) :
    (step f).numVars < f.numVars := by
  cases single : LowDegreeProjection.pick f with
  | some v => simpa only [step,single] using LowDegreeProjection.step_decreases single
  | none =>
    cases pair : first f with
    | none => exact (canMove ⟨single,pair⟩).elim
    | some q =>
      obtain ⟨ok,left,right⟩ := first_spec pair
      simpa [step,single,pairStep,pair] using TwoTerminal.reduce_decreases ok left right

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.numVars ≤ n) :
    LowDegreeProjection.pick (step^[n] f) = none ∧ first (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    by_contra bad
    have progress := step_decreases (f := f) bad
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases ready : LowDegreeProjection.pick f = none ∧ first f = none
    · rw [step_of_stopped ready.1 ready.2]
      have same (i : Nat) : step^[i] f = f := by
        induction i with
        | zero => rfl
        | succ i rec => rw [Function.iterate_succ_apply',rec,step_of_stopped ready.1 ready.2]
      rwa [same n]
    · have progress := step_decreases ready
      exact ih (step f) (by omega)

theorem prepare_fixed (f : CNF Nat) :
    LowDegreeProjection.pick (prepare f) = none ∧ first (prepare f) = none :=
  fixed_after _ _ (by rw [CNF.length_distinctVars])

theorem no_allowed_pair (f : CNF Nat) {v w : Nat} {e : TwoTerminal.Ends} :
    ¬ TwoTerminal.Allowed (prepare f) 2 e [v,w] := by
  intro ok
  obtain ⟨q,h⟩ := first_complete (prepare_fixed f).1 ok
  rw [(prepare_fixed f).2] at h
  contradiction

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have inv (n : Nat) : ∀ g : CNF Nat, (step^[n] g).Satisfiable ↔ g.Satisfiable := by
    induction n with
    | zero => exact fun _ => Iff.rfl
    | succ n ih => intro g; rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat _)
  exact inv _ _

theorem prepare_length (f : CNF Nat) : (prepare f).length ≤ f.length + 4 * f.numVars := by
  have stepBound (g : CNF Nat) : (step g).length ≤ g.length + 4 := by
    obtain ⟨retained,added,eq,sub,bound,_⟩ := step_shape g
    rw [eq,List.length_append]
    exact Nat.add_le_add sub.length_le bound
  have iter (n : Nat) : (step^[n] f).length ≤ f.length + 4 * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have next := (stepBound (step^[n] f)).trans (Nat.add_le_add_right ih 4)
      simpa [Nat.mul_succ,Nat.add_assoc] using next
  simpa only [prepare,CNF.length_distinctVars] using iter f.distinctVars.length

private theorem iterate_binary (n : Nat) {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) :
    ∀ r ∈ step^[n] f, r.length ≤ 2 := by
  intro r hr
  by_contra! wide
  have keep (n : Nat) : r ∈ step^[n] f → r ∈ f := by
    induction n with
    | zero => exact id
    | succ n ih => rw [Function.iterate_succ_apply']; exact fun h => ih (step_wide h wide)
  exact not_le_of_gt wide (width r (keep _ hr))

theorem prepare_binary_from_single {f : CNF Nat}
    (width : ∀ r ∈ LowDegreeProjection.prepare f, r.length ≤ 2) :
    ∀ r ∈ prepare f, r.length ≤ 2 := by
  have replay (n : Nat) (g : CNF Nat)
      (small : ∀ r ∈ LowDegreeProjection.step^[n] g, r.length ≤ 2) :
      ∀ r ∈ step^[n] g, r.length ≤ 2 := by
    induction n generalizing g with
    | zero => exact small
    | succ n ih =>
      cases single : LowDegreeProjection.pick g with
      | some v =>
        rw [Function.iterate_succ_apply,step,single]
        rw [Function.iterate_succ_apply] at small
        exact ih _ small
      | none =>
        have same (i : Nat) : LowDegreeProjection.step^[i] g = g := by
          induction i with
          | zero => rfl
          | succ i rec => simp only [Function.iterate_succ_apply',rec,LowDegreeProjection.step,single,Option.elim_none]
        rw [same] at small
        exact iterate_binary _ small
  exact replay _ _ width

end CanonicalResidual.LowDegreePair
