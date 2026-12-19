import ResidualComponentCutLocalClosure

/-! A completed round either stops or removes an occurring variable. -/
namespace CanonicalResidual.ComponentCutLocalClosure

open Cslib.Logic.PL
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
open SemanticSupport

private theorem dedup_vars (f : CNF Nat) : (CNF.vars f.dedup) ⊆ f.vars := by
  intro x used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,hb⟩

theorem learned_vars (f : CNF Nat) : (learned f).vars ⊆ f.vars := by
  intro x used
  have inStrengthened := dedup_vars (GuardResolutionChains.strengthen f) used
  exact CNF.mem_distinctVars.mp (GuardResolutionChains.strengthen_names f (CNF.mem_distinctVars.mpr inStrengthened))

private theorem output_vars (p : BoundedPivot.Input) :
    (BoundedPivot.output p).vars ⊆ p.1.vars := by
  intro x used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨d,hd,signed⟩ := List.mem_flatten.mp
    (BoundedPivot.output_literals (p := p) (List.mem_flatten.mpr ⟨r,hr,hb⟩))
  exact CNF.mem_vars.mpr ⟨d,hd,b,signed⟩

theorem step_constraints {s : Stage} (width : RowBound s.2 3) (unique : s.2.Nodup) :
    RowBound (step s).2 3 ∧ (step s).2.Nodup ∧ (step s).2.vars ⊆ s.2.vars := by
  cases done : s.1 with
  | true => rw [step_stopped done]; exact ⟨width,unique,List.Subset.refl _⟩
  | false =>
    cases h : BoundedPivot.pick (learned s.2) with
    | none =>
      rw [step_none done h]
      exact ⟨learned_width width,List.nodup_dedup _,learned_vars _⟩
    | some v =>
      rw [step_some done h]
      refine ⟨?_,List.nodup_dedup _,fun _ used => learned_vars _ (output_vars _ (dedup_vars _ used))⟩
      intro r used
      exact (BoundedPivot.output_row_cases (BoundedPivot.picked_admissible h) (List.mem_dedup.mp used)).elim
        (learned_width width r) id

def StateBound (f : CNF Nat) (s : Stage) : Prop :=
  (RowBound s.2 3 ∧ s.2.Nodup ∧ s.2.vars ⊆ f.vars) ∨ s = (true,f)

theorem start_bound (f : CNF Nat) : StateBound f (start f) := by
  unfold start
  split
  · rename_i checked
    exact Or.inl ⟨fun r used => (widthCheck_iff f).mp checked r (List.mem_dedup.mp used),
      List.nodup_dedup _,dedup_vars f⟩
  · exact Or.inr rfl

theorem step_bound {f : CNF Nat} {s : Stage} (bound : StateBound f s) : StateBound f (step s) := by
  rcases bound with ⟨width,unique,source⟩ | rfl
  · obtain ⟨short,nd,sub⟩ := step_constraints width unique
    exact Or.inl ⟨short,nd,fun _ used => source (sub used)⟩
  · exact Or.inr (step_stopped rfl)

theorem prepare_width {f : CNF Nat} (width : RowBound f 3) : RowBound (prepare f) 3 := by
  have trace (n : Nat) : StateBound f (step^[n] (start f)) := by
    induction n with
    | zero => exact start_bound f
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_bound ih
  rcases trace (f.distinctVars.length+1) with ⟨short,_,_⟩ | same
  · exact short
  · unfold prepare prepareState
    rw [same]
    exact width

private theorem numVars_le_of_subset {g f : CNF Nat} (sub : g.vars ⊆ f.vars) :
    g.numVars ≤ f.numVars := by
  rw [← CNF.length_distinctVars,← CNF.length_distinctVars]
  exact g.nodup_distinctVars.length_le_of_subset fun _ h =>
    CNF.mem_distinctVars.mpr (sub (CNF.mem_distinctVars.mp h))

theorem step_strict {s : Stage} (before : s.1 = false) (after : (step s).1 = false) :
    (step s).2.numVars < s.2.numVars := by
  let g := learned s.2
  cases h : BoundedPivot.pick (learned s.2) with
  | none => rw [step_none before h] at after; contradiction
  | some v =>
    rw [step_some before h]
    have live : v ∈ g.vars := List.mem_of_find?_eq_some h
    let out := BoundedPivot.output (g,v)
    have included : out.vars.toFinset ⊆ g.vars.toFinset :=
      fun _ used => List.mem_toFinset.mpr (output_vars (g,v) (List.mem_toFinset.mp used))
    have separate : out.vars.toFinset ≠ g.vars.toFinset := by
      intro equal
      have inside : v ∈ out.vars.toFinset := equal ▸ List.mem_toFinset.mpr live
      exact BoundedPivot.output_notMem (g,v) (List.mem_toFinset.mp inside)
    have decrease : out.numVars < g.numVars :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨included,separate⟩)
    exact ((numVars_le_of_subset (dedup_vars out)).trans_lt decrease).trans_le
      (numVars_le_of_subset (learned_vars s.2))

private theorem stopped_after (n : Nat) (s : Stage) (enough : s.2.numVars < n) :
    (step^[n] s).1 = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases done : s.1 with
    | true =>
      rw [Function.iterate_fixed (step_stopped done)]
      exact done
    | false =>
      rw [Function.iterate_succ_apply]
      cases next : (step s).1 with
      | true => rw [Function.iterate_fixed (step_stopped next)]; exact next
      | false => exact ih (step s) ((step_strict done next).trans_le (Nat.le_of_lt_succ enough))

private theorem no_pivot_after {s : Stage} (stopped : s.1 = true → BoundedPivot.pick s.2 = none)
    (n : Nat) : (step^[n] s).1 = true → BoundedPivot.pick (step^[n] s).2 = none := by
  induction n with
  | zero => exact stopped
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let prev := step^[n] s
    change (step prev).1 = true → BoundedPivot.pick (step prev).2 = none
    cases done : prev.1 with
    | true =>
      rw [step_stopped done]
      exact ih
    | false =>
      cases h : BoundedPivot.pick (learned prev.2) with
      | none => rw [step_none done h]; exact fun _ => h
      | some v => rw [step_some done h]; simp

theorem prepare_stopped (f : CNF Nat) : (prepareState f).1 = true := by
  apply stopped_after
  rw [CNF.length_distinctVars]
  unfold start
  split
  · exact (numVars_le_of_subset (dedup_vars f)).trans_lt (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

theorem prepare_no_pivot {f : CNF Nat} (width : RowBound f 3) :
    BoundedPivot.pick (prepare f) = none := by
  exact no_pivot_after (s := start f)
    (by simp [start, (widthCheck_iff f).mpr width]) _ (prepare_stopped f)

end CanonicalResidual.ComponentCutLocalClosure
