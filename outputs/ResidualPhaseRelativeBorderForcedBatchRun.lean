import ResidualPhaseRelativeBorderForcedBatch

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch

open Cslib.Logic.PL Cslib.Complexity

def step (f : CNF Nat) : CNF Nat := Learn.jointStep (restrict f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  (Learn.joint_sat (restrict f)).trans (restrict_sat f)

theorem step_bits (f : CNF Nat) : Minimum.bits (step f) ≤ Minimum.bits f :=
  (Learn.joint_bits (restrict f)).trans (restrict_bits f)

theorem step_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈step f, r.length ≤ 3 :=
  Learn.joint_width (restrict_width wide)

private theorem vars_count {f g : CNF Nat} (sub : g.distinctVars ⊆ f.distinctVars) : g.numVars ≤ f.numVars := by
  simpa only [CNF.length_distinctVars] using g.nodup_distinctVars.length_le_of_subset sub

theorem step_descends {f : CNF Nat} (moves : step f ≠ f) : Learn.rank (step f) < Learn.rank f := by
  by_cases empty : forced f = []
  · have same : restrict f = f := by simp [restrict,empty]
    rw [step,same] at moves ⊢
    exact Learn.joint_descends moves
  · have drops := (vars_count (Learn.joint_vars (restrict f))).trans_lt (restrict_descends empty)
    exact Nat.add_lt_add_of_le_of_lt (step_bits f) drops

theorem step_fixed_iff (f : CNF Nat) : step f = f ↔ forced f = [] ∧ Learn.jointStep f = f := by
  constructor
  · intro same
    have nil : forced f = [] := by
      by_contra pending
      have drops := (vars_count (Learn.joint_vars (restrict f))).trans_lt (restrict_descends pending)
      change (step f).numVars < f.numVars at drops
      rw [same] at drops
      exact (Nat.lt_irrefl _) drops
    exact ⟨nil,by simpa [step,restrict,nil] using same⟩
  · rintro ⟨nil,stable⟩
    simpa [step,restrict,nil] using stable

def run (f : CNF Nat) : CNF Nat := step^[Learn.rank f] f

private theorem iterate_fixed (k : Nat) (f : CNF Nat) (enough : Learn.rank f ≤ k) : step (step^[k] f) = step^[k] f := by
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

theorem run_fixed (f : CNF Nat) : forced (run f) = [] ∧ Learn.jointStep (run f) = run f :=
  (step_fixed_iff _).mp (iterate_fixed _ _ le_rfl)

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have holds (k : Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact holds _

theorem run_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈run f, r.length ≤ 3 := by
  have holds (k : Nat) : ∀r∈step^[k] f, r.length ≤ 3 := by
    induction k with
    | zero => exact wide
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact holds _

def solveFixed (f : CNF Nat) : Option Bool :=
  let g := run f
  (HullSplit.solve g).orElse (fun _ => Pool.solve g)

theorem solveFixed_exact {f : CNF Nat} {b : Bool} (tested : solveFixed f = some b) : b = true ↔ f.Satisfiable := by
  let g := run f
  change (HullSplit.solve g).orElse (fun _ => Pool.solve g) = some b at tested
  cases h : HullSplit.solve g with
  | none => exact (Pool.solve_exact (by simpa [h] using tested)).trans (run_sat f)
  | some x => exact (HullSplit.solve_exact (h.trans (by simpa [h] using tested))).trans (run_sat f)

def solve (f : CNF Nat) : Option Bool :=
  let g := restrict f
  (HullSplit.solve g).orElse (fun _ => solveFixed g)

theorem solve_exact {f : CNF Nat} {b : Bool} (tested : solve f = some b) : b = true ↔ f.Satisfiable := by
  let g := restrict f
  change (HullSplit.solve g).orElse (fun _ => solveFixed g) = some b at tested
  cases h : HullSplit.solve g with
  | none => exact (solveFixed_exact (by simpa [h] using tested)).trans (restrict_sat f)
  | some x => exact (HullSplit.solve_exact (h.trans (by simpa [h] using tested))).trans (restrict_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch
