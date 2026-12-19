import ResidualPhaseRelativeBorderClauseRefutation

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity

def step (f : CNF Nat) : CNF Nat := ForcedBatch.step (sweep f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  (ForcedBatch.step_sat (sweep f)).trans (exists_congr fun a => by rw [sweep_eval])

theorem step_bits (f : CNF Nat) : Minimum.bits (step f) ≤ Minimum.bits f :=
  (ForcedBatch.step_bits (sweep f)).trans (sweep_bits f)

theorem step_width {f : CNF Nat} (wide : ∀r∈f, r.length≤3) : ∀r∈step f, r.length≤3 :=
  ForcedBatch.step_width (sweep_width wide)

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := fun _ h =>
  sweep_vars f (ForcedBatch.restrict_vars _ (Learn.joint_vars _ h))

private theorem installed_decrease {f : CNF Nat} (changed : sweep f ≠ f) :
    Minimum.bits (step f) < Minimum.bits f := by
  have no : ¬ Ready f := fun ready => changed ((sweep_fixed_iff _).mpr ready)
  unfold Ready at no
  push Not at no
  obtain ⟨r,hr,l,hl,hit⟩ := no
  exact (ForcedBatch.step_bits _).trans_lt (sweep_strict hr hl (Bool.eq_true_of_not_eq_false hit))

theorem step_descends {f : CNF Nat} (changed : step f ≠ f) : Learn.rank (step f) < Learn.rank f := by
  by_cases same : sweep f = f
  · rw [step,same] at changed ⊢
    exact ForcedBatch.step_descends changed
  · have names : (step f).numVars ≤ f.numVars := by
      simpa only [CNF.length_distinctVars] using (step f).nodup_distinctVars.length_le_of_subset (step_vars f)
    exact Nat.add_lt_add_of_lt_of_le (installed_decrease same) names

theorem step_fixed_iff (f : CNF Nat) : step f=f ↔ Ready f ∧ ForcedBatch.forced f=[] ∧ Learn.jointStep f=f := by
  constructor
  · intro same
    have sweepSame : sweep f=f := by
      by_contra different
      have drops := installed_decrease different
      rw [same] at drops
      omega
    exact ⟨(sweep_fixed_iff _).mp sweepSame,(ForcedBatch.step_fixed_iff _).mp
      (by simpa only [step,sweepSame] using same)⟩
  · rintro ⟨ready,stable⟩
    simpa only [step,(sweep_fixed_iff _).mpr ready] using (ForcedBatch.step_fixed_iff _).mpr stable

def run (f : CNF Nat) : CNF Nat := step^[Learn.rank f] f

private theorem iterate_fixed (k : Nat) (f : CNF Nat) (enough : Learn.rank f ≤ k) :
    step (step^[k] f) = step^[k] f := by
  induction k generalizing f with
  | zero =>
    by_contra moves
    have smaller := step_descends (f := f) moves
    omega
  | succ k ih =>
    by_cases same : step f = f
    · simpa only [Function.iterate_fixed same] using same
    · have smaller := step_descends same
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem run_fixed (f : CNF Nat) : Ready (run f) ∧ ForcedBatch.forced (run f)=[] ∧ Learn.jointStep (run f)=run f :=
  (step_fixed_iff _).mp (iterate_fixed _ _ le_rfl)

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have holds (k : Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact holds _

theorem run_width {f : CNF Nat} (wide : ∀r∈f, r.length≤3) : ∀r∈run f, r.length≤3 := by
  have holds (k : Nat) : ∀r∈step^[k] f, r.length≤3 := by
    induction k with
    | zero => exact wide
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact holds _

def solve (f : CNF Nat) : Option Bool :=
  let g := run f
  (HullSplit.solve g).orElse (fun _ => Pool.solve g)

theorem solve_exact {f : CNF Nat} {b : Bool} (tested : solve f=some b) : b=true ↔ f.Satisfiable := by
  let g := run f
  change (HullSplit.solve g).orElse (fun _ => Pool.solve g)=some b at tested
  cases h : HullSplit.solve g with
  | none => exact (Pool.solve_exact (by simpa [h] using tested)).trans (run_sat f)
  | some x => exact (HullSplit.solve_exact (h.trans (by simpa [h] using tested))).trans (run_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
