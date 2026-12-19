import ResidualPhaseRelativeBorderNeutralPivot

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot

open Cslib.Logic.PL Cslib.Complexity

def step (f : CNF Nat) : CNF Nat :=
  let g := sweep f
  if g=f then ClauseRefutation.step f else g

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  dsimp only [step]
  split
  · exact ClauseRefutation.step_sat f
  · exact sweep_sat f

theorem step_bits (f : CNF Nat) : Minimum.bits (step f)≤Minimum.bits f := by
  dsimp only [step]
  split
  · exact ClauseRefutation.step_bits f
  · exact sweep_bits f

theorem step_width {f : CNF Nat} (wide : ∀ r∈f, r.length≤3) : ∀ r∈step f, r.length≤3 := by
  dsimp only [step]
  split
  · exact ClauseRefutation.step_width wide
  · exact fun r hr => wide r ((sweep_sublist f).subset hr)

theorem step_descends {f : CNF Nat} (changed : step f≠f) : Learn.rank (step f)<Learn.rank f := by
  by_cases same : sweep f=f
  · simp only [step,same,ite_true] at changed ⊢
    exact ClauseRefutation.step_descends changed
  · simp only [step,same,ite_false]
    have count : (sweep f).numVars≤f.numVars := by
      simpa only [CNF.length_distinctVars] using (sweep f).nodup_distinctVars.length_le_of_subset
        (show (sweep f).distinctVars ⊆ f.distinctVars from fun _ h => (sweep_vars h).1)
    exact Nat.add_lt_add_of_lt_of_le (sweep_bits_drop same) count

theorem step_fixed_iff (f : CNF Nat) : step f=f ↔ candidates f=[] ∧ ClauseRefutation.step f=f := by
  by_cases same : sweep f=f
  · simp [step,same,(sweep_fixed_iff f).mp same]
  · have pending : candidates f≠[] := fun h => same ((sweep_fixed_iff f).mpr h)
    simp only [step,same,ite_false,pending,false_and]

def run (f : CNF Nat) : CNF Nat := step^[Learn.rank f] f

private theorem iterate_fixed (k : Nat) (f : CNF Nat) (enough : Learn.rank f≤k) :
    step (step^[k] f)=step^[k] f := by
  induction k generalizing f with
  | zero =>
    by_contra moves
    have drops := step_descends (f := f) moves
    omega
  | succ k ih =>
    by_cases same : step f=f
    · simpa only [Function.iterate_fixed same] using same
    · have drops := step_descends same
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem run_fixed (f : CNF Nat) : candidates (run f)=[] ∧ ClauseRefutation.step (run f)=run f :=
  (step_fixed_iff _).mp (iterate_fixed _ _ le_rfl)

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact each _

theorem run_width {f : CNF Nat} (wide : ∀ r∈f, r.length≤3) : ∀ r∈run f, r.length≤3 := by
  have each (k : Nat) : ∀ r∈step^[k] f, r.length≤3 := by
    induction k with
    | zero => exact wide
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact each _

def solve (f : CNF Nat) : Option Bool :=
  let g := run f
  (HullSplit.solve g).orElse (fun _ => Pool.solve g)

theorem solve_exact {f : CNF Nat} {b : Bool} (tested : solve f=some b) : b=true ↔ f.Satisfiable := by
  let g := run f
  change (HullSplit.solve g).orElse (fun _ => Pool.solve g)=some b at tested
  cases h : HullSplit.solve g with
  | none => exact (Pool.solve_exact (by simpa [h] using tested)).trans (run_sat f)
  | some x => exact (HullSplit.solve_exact (h.trans (by simpa [h] using tested))).trans (run_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot
