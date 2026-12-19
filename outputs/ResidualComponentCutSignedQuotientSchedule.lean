import ResidualComponentCutSignedQuotient
import ResidualComponentCutLocalClosureFixed

/-! Alternate full local closure with the binary-frame quotient until both settle. -/
namespace CanonicalResidual.ComponentCutSignedQuotient

open Cslib.Logic.PL
open SemanticSupport
open ComponentCutLocalClosure (Stage StateBound)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

def afterLocal (job : CNF Nat × List ParityReach.Edge) : Stage :=
  if job.2.isEmpty then (true,job.1) else (false,BinaryQuotient.contract job.1 job.2)

def step (s : Stage) : Stage :=
  if s.1 then s else
    let g := ComponentCutLocalClosure.prepare s.2
    afterLocal (g,BinaryQuotient.edges g)

def prepareState (f : CNF Nat) : Stage := step^[f.distinctVars.length+1] (ComponentCutLocalClosure.start f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem step_stopped {s : Stage} (done : s.1 = true) : step s = s := by simp [step,done]

theorem step_no_edge {s : Stage} (active : s.1 = false)
    (empty : BinaryQuotient.edges (ComponentCutLocalClosure.prepare s.2) = []) :
    step s = (true,ComponentCutLocalClosure.prepare s.2) := by
  simp [step,active,afterLocal,empty]

theorem step_has_edge {s : Stage} (active : s.1 = false)
    (found : BinaryQuotient.edges (ComponentCutLocalClosure.prepare s.2) ≠ []) :
    step s = (false,BinaryQuotient.prepare (ComponentCutLocalClosure.prepare s.2)) := by
  have hit : (BinaryQuotient.edges (ComponentCutLocalClosure.prepare s.2)).isEmpty = false :=
    Bool.eq_false_iff.mpr (fun test => found (List.isEmpty_iff.mp test))
  simp [step,active,afterLocal,hit,BinaryQuotient.prepare]

private theorem local_stage_bound (f : CNF Nat) : StateBound f (ComponentCutLocalClosure.prepareState f) := by
  have trace (n : Nat) : StateBound f (ComponentCutLocalClosure.step^[n] (ComponentCutLocalClosure.start f)) := by
    induction n with
    | zero => exact ComponentCutLocalClosure.start_bound f
    | succ n ih => rw [Function.iterate_succ_apply']; exact ComponentCutLocalClosure.step_bound ih
  exact trace _

private theorem local_names (f : CNF Nat) : (ComponentCutLocalClosure.prepare f).vars ⊆ f.vars := by
  rcases local_stage_bound f with ⟨_,_,sub⟩ | eq
  · exact sub
  · unfold ComponentCutLocalClosure.prepare
    rw [eq]

private theorem quotient_names (f : CNF Nat) : (BinaryQuotient.prepare f).vars ⊆ f.vars := by
  intro x used
  exact HornPair.quotientWith_names _ _ (HornPair.clean_names _
    (SignedSaturation.dedup_names _ used))

theorem step_constraints {s : Stage} (width : RowBound s.2 3) (unique : s.2.Nodup) :
    RowBound (step s).2 3 ∧ (step s).2.Nodup ∧ (step s).2.vars ⊆ s.2.vars := by
  cases stop : s.1 with
  | true => rw [step_stopped stop]; exact ⟨width,unique,List.Subset.refl _⟩
  | false =>
    let g := ComponentCutLocalClosure.prepare s.2
    have bounds : RowBound g 3 := ComponentCutLocalClosure.prepare_width width
    have nodup : g.Nodup := by
      rcases local_stage_bound s.2 with ⟨_,nd,_⟩ | same
      · exact nd
      · unfold g ComponentCutLocalClosure.prepare
        rw [same]
        exact unique
    by_cases empty : BinaryQuotient.edges g = []
    · rw [step_no_edge stop empty]
      exact ⟨bounds,nodup,local_names _⟩
    · rw [step_has_edge stop empty]
      exact ⟨BinaryQuotient.prepare_width bounds,List.nodup_dedup _,
        fun _ used => local_names _ (quotient_names _ used)⟩

theorem step_bound {f : CNF Nat} {s : Stage} (bound : StateBound f s) : StateBound f (step s) := by
  rcases bound with ⟨width,unique,source⟩ | rfl
  · obtain ⟨fits,nd,sub⟩ := step_constraints width unique
    exact Or.inl ⟨fits,nd,fun _ used => source (sub used)⟩
  · exact Or.inr (step_stopped rfl)

theorem iterate_bound (f : CNF Nat) (n : Nat) :
    StateBound f (step^[n] (ComponentCutLocalClosure.start f)) := by
  induction n with
  | zero => exact ComponentCutLocalClosure.start_bound f
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_bound ih

theorem prepare_state_bound (f : CNF Nat) : StateBound f (prepareState f) :=
  iterate_bound f _

private theorem state_width {f : CNF Nat} (width : RowBound f 3) (n : Nat) :
    RowBound (step^[n] (ComponentCutLocalClosure.start f)).2 3 := by
  rcases iterate_bound f n with ⟨bound,_,_⟩ | eq
  · exact bound
  · rw [eq]
    exact width

theorem prepare_width {f : CNF Nat} (width : RowBound f 3) : RowBound (prepare f) 3 :=
  state_width width _

theorem step_strict {s : Stage} (active : s.1 = false) (next : (step s).1 = false) :
    (step s).2.numVars < s.2.numVars := by
  let g := ComponentCutLocalClosure.prepare s.2
  by_cases empty : BinaryQuotient.edges g = []
  · rw [step_no_edge active empty] at next
    contradiction
  · rw [step_has_edge active empty]
    exact (BinaryQuotient.prepare_strict empty).trans_le (SignedSaturation.vars_bound (local_names _))

theorem stopped_after_of (advance : Stage → Stage)
    (absorbs : ∀ {s}, s.1 = true → advance s = s)
    (shrinks : ∀ {s}, s.1 = false → (advance s).1 = false → (advance s).2.numVars < s.2.numVars)
    (n : Nat) (s : Stage) (enough : s.2.numVars < n) :
    (advance^[n] s).1 = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases done : s.1 with
    | true => rw [Function.iterate_fixed (absorbs done)]; exact done
    | false =>
      rw [Function.iterate_succ_apply]
      cases next : (advance s).1 with
      | true => rw [Function.iterate_fixed (absorbs next)]; exact next
      | false => exact ih (advance s) ((shrinks done next).trans_le (Nat.le_of_lt_succ enough))

theorem prepare_stopped (f : CNF Nat) : (prepareState f).1 = true := by
  apply stopped_after_of step (fun h => step_stopped h) (fun h hn => step_strict h hn)
  rw [CNF.length_distinctVars]
  unfold ComponentCutLocalClosure.start
  split
  · exact (SignedSaturation.vars_bound (SignedSaturation.dedup_names f)).trans_lt (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

def Fixed (f : CNF Nat) : Prop :=
  ComponentCutLocalClosure.Fixed f ∧ BinaryQuotient.edges f = []

theorem prepare_fixed {f : CNF Nat} (width : RowBound f 3) : Fixed (prepare f) := by
  have trace (n : Nat) :
      (step^[n] (ComponentCutLocalClosure.start f)).1 = true →
        Fixed (step^[n] (ComponentCutLocalClosure.start f)).2 := by
    induction n with
    | zero => simp [ComponentCutLocalClosure.start,(ComponentCutLocalClosure.widthCheck_iff f).mpr width]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let prev := step^[n] (ComponentCutLocalClosure.start f)
      change (step prev).1 = true → Fixed (step prev).2
      cases h : prev.1 with
      | true => rw [step_stopped h]; exact ih
      | false =>
        by_cases empty : BinaryQuotient.edges (ComponentCutLocalClosure.prepare prev.2) = []
        · rw [step_no_edge h empty]
          exact fun _ => ⟨ComponentCutLocalClosure.prepare_fixed (state_width width n),empty⟩
        · rw [step_has_edge h empty]; simp
  exact trace _ (prepare_stopped f)

private theorem step_sat (s : Stage) : (step s).2.Satisfiable ↔ s.2.Satisfiable := by
  cases stop : s.1 with
  | true => rw [step_stopped stop]
  | false =>
    by_cases empty : BinaryQuotient.edges (ComponentCutLocalClosure.prepare s.2) = []
    · rw [step_no_edge stop empty]
      exact ComponentCutLocalClosure.prepare_sat _
    · rw [step_has_edge stop empty]
      exact (BinaryQuotient.prepare_sat _).trans (ComponentCutLocalClosure.prepare_sat _)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have trace (n : Nat) : (step^[n] (ComponentCutLocalClosure.start f)).2.Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,ComponentCutLocalClosure.start]
      split
      · simp [CNF.Satisfiable,CNF.eval_eq_true_iff]
      · rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  exact trace _

theorem step_rows {input : Fact Nat → Prop} {w : Nat} (three : 3 ≤ w) {s : Stage}
    (width : RowBound s.2 3) (rows : RowsFrom input w s.2) : RowsFrom input w (step s).2 := by
  cases stop : s.1 with
  | true => rwa [step_stopped stop]
  | false =>
    let g := ComponentCutLocalClosure.prepare s.2
    have all : RowsFrom input w g := by
      intro r used
      exact transfer_rows le_rfl (ComponentCutLocalClosure.prepare_rows three width r used) rows
    by_cases empty : BinaryQuotient.edges g = []
    · rwa [step_no_edge stop empty]
    · rw [step_has_edge stop empty]
      exact quotient_rows ((by decide : 2 ≤ 3).trans three)
        (fun r used => (ComponentCutLocalClosure.prepare_width width r used).trans three) all

theorem prepare_rows {f : CNF Nat} {w : Nat} (three : 3 ≤ w) (width : RowBound f 3) :
    RowsFrom (ClauseInputs f) w (prepare f) := by
  have trace (n : Nat) : RowsFrom (ClauseInputs f) w (step^[n] (ComponentCutLocalClosure.start f)).2 := by
    induction n with
    | zero =>
      have original := row_input (fun r used => (width r used).trans three)
      rw [Function.iterate_zero_apply,ComponentCutLocalClosure.start,
        ite_eq_left ((ComponentCutLocalClosure.widthCheck_iff f).mpr width)]
      exact fun r used => original r (List.mem_dedup.mp used)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_rows three (state_width width n) ih
  exact trace _

end CanonicalResidual.ComponentCutSignedQuotient
