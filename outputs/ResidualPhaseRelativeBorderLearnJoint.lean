import ResidualPhaseRelativeBorderLearn

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Learn

open Cslib.Logic.PL Cslib.Complexity

theorem step_origin {f : CNF Nat} {r : Clause Nat} (used : r∈step f) : ∃ source∈f, r.Sublist source := by
  obtain ⟨source,seen,rfl⟩ := List.mem_map.mp ((clean_sublist (sweep f)).subset used)
  exact ⟨source,seen,shorten_sublist f source⟩

theorem step_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈step f, r.length ≤ 3 := by
  intro r used
  obtain ⟨source,seen,sub⟩ := step_origin used
  exact sub.length_le.trans (wide source seen)

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v live
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨source,hs,sub⟩ := step_origin hr
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨source,hs,b,sub.subset hl⟩)

private theorem count_le {f g : CNF Nat} (sub : g.distinctVars ⊆ f.distinctVars) : g.numVars ≤ f.numVars := by
  simpa only [CNF.length_distinctVars] using g.nodup_distinctVars.length_le_of_subset sub

def jointStep (f : CNF Nat) : CNF Nat := Search.step (step f)

def rank (f : CNF Nat) : Nat := Minimum.bits f + f.numVars

theorem joint_sat (f : CNF Nat) : (jointStep f).Satisfiable ↔ f.Satisfiable :=
  (Search.step_invariants (step f)).1.trans (exists_congr fun a => by rw [step_eval])

theorem joint_bits (f : CNF Nat) : Minimum.bits (jointStep f) ≤ Minimum.bits f :=
  (Search.step_invariants (step f)).2.1.trans (step_bits f)

theorem joint_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈jointStep f, r.length ≤ 3 :=
  (Search.step_invariants (step f)).2.2.2 (step_width wide)

theorem joint_vars (f : CNF Nat) : (jointStep f).distinctVars ⊆ f.distinctVars := fun _ h =>
  step_vars f ((Search.step_invariants (step f)).2.2.1 h)

theorem joint_descends {f : CNF Nat} (moves : jointStep f ≠ f) : rank (jointStep f) < rank f := by
  by_cases stable : step f = f
  · cases found : Search.detect f with
    | none => exact (moves (by simp [jointStep,stable,Search.step,found])).elim
    | some out =>
      have more : (jointStep f).numVars < f.numVars := by
        simpa only [jointStep,stable] using Search.step_descends found
      exact Nat.add_lt_add_of_le_of_lt (joint_bits f) more
  · have less := (Search.step_invariants (step f)).2.1.trans_lt (step_descends stable)
    exact Nat.add_lt_add_of_lt_of_le less (count_le (joint_vars f))

theorem joint_fixed_iff (f : CNF Nat) : jointStep f = f ↔ step f = f ∧ Search.detect f = none := by
  constructor
  · intro same
    have learn : step f = f := by
      by_contra changeHere
      have less := (Search.step_invariants (step f)).2.1.trans_lt (step_descends changeHere)
      change Minimum.bits (jointStep f) < Minimum.bits f at less
      rw [same] at less
      exact (Nat.lt_irrefl _) less
    refine ⟨learn,?_⟩
    cases found : Search.detect f with
    | none => rfl
    | some out =>
      have drops := Search.step_descends found
      rw [show Search.step f = f by simpa only [jointStep,learn] using same] at drops
      exact ((Nat.lt_irrefl _) drops).elim
  · rintro ⟨learn,idle⟩
    simp [jointStep,learn,Search.step,idle]

def jointRun (f : CNF Nat) : CNF Nat := jointStep^[rank f] f

private theorem joint_iterate_fixed (k : Nat) (f : CNF Nat) (enough : rank f ≤ k) :
    jointStep (jointStep^[k] f) = jointStep^[k] f := by
  induction k generalizing f with
  | zero =>
    by_contra moves
    have drops := joint_descends (f := f) moves
    omega
  | succ k ih =>
    by_cases same : jointStep f = f
    · simpa only [Function.iterate_fixed same] using same
    · have drops := joint_descends same
      rw [Function.iterate_succ_apply]
      exact ih (jointStep f) (by omega)

theorem jointRun_fixed (f : CNF Nat) :
    Ready (jointRun f) ∧ GuardObstruction.clean (jointRun f) = jointRun f ∧ Search.detect (jointRun f) = none := by
  obtain ⟨learn,search⟩ := (joint_fixed_iff _).mp (joint_iterate_fixed _ _ le_rfl)
  exact ⟨(step_fixed_iff _).mp learn |>.1,(step_fixed_iff _).mp learn |>.2,search⟩

theorem jointRun_sat (f : CNF Nat) : (jointRun f).Satisfiable ↔ f.Satisfiable := by
  have preserves (k : Nat) : (jointStep^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',joint_sat,ih]
  exact preserves _

theorem jointRun_width {f : CNF Nat} (wide : ∀r∈f, r.length ≤ 3) : ∀r∈jointRun f, r.length ≤ 3 := by
  have preserves (k : Nat) : ∀r∈jointStep^[k] f, r.length ≤ 3 := by
    induction k with
    | zero => exact wide
    | succ k ih => rw [Function.iterate_succ_apply']; exact joint_width ih
  exact preserves _

def solve (f : CNF Nat) : Option Bool :=
  let g := jointRun f
  (HullSplit.solve g).orElse (fun _ => Pool.solve g)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  let g := jointRun f
  change (HullSplit.solve g).orElse (fun _ => Pool.solve g) = some b at hit
  cases h : HullSplit.solve g with
  | none => exact (Pool.solve_exact (by simpa [h] using hit)).trans (jointRun_sat f)
  | some b' => exact (HullSplit.solve_exact (h.trans (by simpa [h] using hit))).trans (jointRun_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.Learn
