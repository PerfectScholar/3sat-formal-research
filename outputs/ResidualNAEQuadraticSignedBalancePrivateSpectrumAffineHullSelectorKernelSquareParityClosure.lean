import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open _root_.CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback (Link Bounded Live)
set_option maxHeartbeats 2600000

abbrev Action := Option (Option Link)

def action (ns : List Nat) (g : Equations) : Action :=
  if XORSAT.solve g then some (choose ns g) else none

theorem action_none (vs : System) (g : Equations) (sound : ∀ a,Satisfies vs a → g.Holds a)
    (h : action (names vs) g=none) : ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  have ok := (XORSAT.solve_eq_true_iff _).mpr ⟨a,sound a fit⟩
  simp [action,ok] at h

theorem action_link (vs : System) (g : Equations) (sound : ∀ a,Satisfies vs a → g.Holds a)
    (link : Link) (h : action (names vs) g=some (some link)) :
    link.1∈names vs ∧ link.2.1∈names vs ∧ link.1≠link.2.1 ∧
      (∀ a,Satisfies vs a → a link.1=(if link.2.2 then !(a link.2.1) else a link.2.1)) := by
  unfold action at h
  split at h
  · obtain ⟨xm,ym,ne,relation⟩ := choose_sound (names vs) g link (Option.some.inj h)
    exact ⟨xm,ym,ne,fun a fit=>relation a (sound a fit)⟩
  · contradiction

def chooseStep (vs : System) : Action :=
  match action (names vs) (rowRows vs) with
  | none=>none
  | some (some link)=>some (some link)
  | some none=>
    let high := Kernel.prepare (liftSystem vs)
    if bad high.2 high.1.length then none else action (names vs) (board vs high)

theorem choose_step_none (vs : System) (h : chooseStep vs=none) : ¬∃ a,Satisfies vs a := by
  unfold chooseStep at h
  split at h
  · rename_i first
    exact action_none vs _ (row_rows_sound vs) first
  · contradiction
  · dsimp only at h
    split at h
    · rename_i yes
      intro model
      exact bad_reject (liftSystem vs) yes ((lift_exact vs).mpr model)
    · exact action_none vs _ (board_sound vs) h

theorem choose_step_link (vs : System) (link : Link) (h : chooseStep vs=some (some link)) :
    link.1∈names vs ∧ link.2.1∈names vs ∧ link.1≠link.2.1 ∧
      (∀ a,Satisfies vs a → a link.1=(if link.2.2 then !(a link.2.1) else a link.2.1)) := by
  unfold chooseStep at h
  split at h
  · contradiction
  · rename_i link' earlier
    have eq : link'=link := Option.some.inj (Option.some.inj h)
    subst link'
    exact action_link vs _ (row_rows_sound vs) link earlier
  · dsimp only at h
    split at h
    · contradiction
    · exact action_link vs _ (board_sound vs) link h

def step (vs : System) : Option System :=
  (chooseStep vs).map fun link=>link.elim vs (fun p=>Feedback.mergeSystem p vs)

theorem step_none (vs : System) (h : step vs=none) : ¬∃ a,Satisfies vs a := by
  cases hs : chooseStep vs with
  | none => exact choose_step_none vs hs
  | some link => simp [step,hs] at h

theorem step_some (vs after : System) (h : step vs=some after) :
    (∃ a,Satisfies after a)↔∃ a,Satisfies vs a := by
  cases hs : chooseStep vs with
  | none => simp [step,hs] at h
  | some link =>
    cases link with
    | none =>
      have eq : vs=after := by simpa [step,hs] using h
      subst after
      rfl
    | some p =>
      have eq : Feedback.mergeSystem p vs=after := by simpa [step,hs] using h
      rw [←eq]
      exact Feedback.merge_exact vs p (choose_step_link vs p hs).2.2.2

theorem step_contracts (vs after : System) (h : step vs=some after) :
    after=vs ∨ (names after).length<(names vs).length := by
  cases hs : chooseStep vs with
  | none => simp [step,hs] at h
  | some link =>
    cases link with
    | none => exact Or.inl (by simpa [step,hs] using h.symm)
    | some p =>
      have eq : Feedback.mergeSystem p vs=after := by simpa [step,hs] using h
      rw [←eq]
      obtain ⟨xm,ym,ne,_⟩ := choose_step_link vs p hs
      exact Or.inr (Feedback.merge_strict vs p xm ym ne)

theorem step_bounded (initial vs after : System) (bound : Bounded initial vs) (h : step vs=some after) :
    Bounded initial after := by
  cases hs : chooseStep vs with
  | none => simp [step,hs] at h
  | some link =>
    cases link with
    | none =>
      have eq : vs=after := by simpa [step,hs] using h
      subst after
      exact bound
    | some p =>
      have eq : Feedback.mergeSystem p vs=after := by simpa [step,hs] using h
      rw [←eq]
      obtain ⟨_,ym,ne,_⟩ := choose_step_link vs p hs
      exact Feedback.merge_bounded initial vs bound p ym ne

def tick (state : Option System) : Option System := state.bind step

theorem tick_exact (state : Option System) : Live (tick state)↔Live state := by
  cases state with
  | none => rfl
  | some vs =>
    cases h : step vs with
    | none =>
      change Live (step vs)↔_
      rw [h]
      exact (iff_false_intro (step_none vs h)).symm
    | some after =>
      change Live (step vs)↔_
      rw [h]
      exact step_some vs after h

theorem tick_decreases (state : Option System) (changed : tick state≠state) :
    Feedback.measure (tick state)<Feedback.measure state := by
  cases state with
  | none => exact False.elim (changed rfl)
  | some vs =>
    cases h : step vs with
    | none => simp [tick,h,Feedback.measure]
    | some after =>
      rcases step_contracts vs after h with same|smaller
      · exact False.elim (changed (by simp [tick,h,same]))
      · simpa [tick,h,Feedback.measure] using Nat.add_lt_add_right smaller 1

theorem fixed_iterate (state : Option System) (n : Nat) (fixed : tick state=state) :
    tick^[n] state=state := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem iterate_fixed (state : Option System) (n : Nat) (enough : Feedback.measure state≤n) :
    tick (tick^[n] state)=tick^[n] state := by
  induction n generalizing state with
  | zero =>
    cases state with
    | none => rfl
    | some vs => simp [Feedback.measure] at enough
  | succ n ih =>
    by_cases fixed : tick state=state
    · rw [fixed_iterate state (n+1) fixed,fixed]
    · have smaller := tick_decreases state fixed
      rw [Function.iterate_succ_apply]
      exact ih (tick state) (by omega)

theorem iterate_exact (state : Option System) (n : Nat) : Live (tick^[n] state)↔Live state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_exact _).trans ih

theorem reachable_bounded (initial : System) (n : Nat) (after : System)
    (h : tick^[n] (some initial)=some after) : Bounded initial after := by
  induction n generalizing after with
  | zero =>
    obtain rfl := Option.some.inj h
    exact Feedback.initial_bounded initial
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases prior : tick^[n] (some initial) with
    | none => simp [prior,tick] at h
    | some vs =>
      have bound := ih vs prior
      rw [prior] at h
      exact step_bounded initial vs after bound h

abbrev FastState := Bool×Option System

def fastTick (s : FastState) : FastState :=
  if s.1 then s else
    let next := tick s.2
    (next==s.2,next)

def Consistent (s : FastState) : Prop := s.1=true→tick s.2=s.2

theorem fast_consistent (s : FastState) (valid : Consistent s) : Consistent (fastTick s) := by
  by_cases h : s.1=true
  · simpa [fastTick,h] using valid
  · have z : fastTick s=(tick s.2==s.2,tick s.2) := by simp [fastTick,h]
    unfold Consistent
    rw [z]
    intro eq
    have same : tick s.2=s.2 := beq_iff_eq.mp eq
    exact congrArg tick same

theorem fast_next (s : FastState) (valid : Consistent s) : (fastTick s).2=tick s.2 := by
  by_cases h : s.1=true
  · simp [fastTick,h,valid h]
  · simp [fastTick,h]

theorem fast_replay (vs : System) (n : Nat) :
    ((fastTick^[n] (false,some vs)).2=tick^[n] (some vs)) ∧
      Consistent (fastTick^[n] (false,some vs)) := by
  induction n with
  | zero => exact ⟨rfl,by simp [Consistent]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(fast_next _ ih.2).trans (congrArg tick ih.1),fast_consistent _ ih.2⟩

def close (vs : System) : Option System := (fastTick^[(names vs).length+1] (false,some vs)).2

theorem close_fixed (vs : System) : tick (close vs)=close vs := by
  rw [close,(fast_replay vs _).1]
  exact iterate_fixed _ _ (by simp [Feedback.measure])

theorem close_exact (vs : System) : Live (close vs)↔∃ a,Satisfies vs a := by
  rw [close,(fast_replay vs _).1]
  exact iterate_exact _ _

#print axioms choose_step_none
#print axioms choose_step_link
#print axioms step_some
#print axioms step_contracts
#print axioms tick_exact
#print axioms reachable_bounded
#print axioms fast_replay
#print axioms close_fixed
#print axioms close_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity


