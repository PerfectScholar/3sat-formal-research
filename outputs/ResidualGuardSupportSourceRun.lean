import ResidualGuardSupportSourceProjection
import ResidualHornPairSaturationNative
import ResidualTwoTerminalEntry

namespace CanonicalResidual.GuardSupport.SourceProjection

open Cslib.Logic.PL Cslib.Complexity
open Folding (pairRow_exact)

theorem project_widths (f : CNF Nat) (p : Pivot) :
    ((project f p).map List.length).Sublist (f.map List.length) := by
  have eq : (project f p).map List.length = (Folding.outside f p.1).map List.length := by
    simp [project,Folding.fold,List.map_map,Function.comp_def]
  rw [eq]
  exact (List.filter_sublist : (Folding.outside f p.1).Sublist f).map _

theorem project_labels {f : CNF Nat} {p : Pivot} (safe : Safe f p) :
    (project f p).flatten ⊆ f.flatten := by
  intro l used
  obtain ⟨r,inside,seen⟩ := List.mem_flatten.mp used
  obtain ⟨old,oldIn,rfl⟩ := List.mem_map.mp inside
  obtain ⟨x,xIn,rfl⟩ := List.mem_map.mp seen
  by_cases replaced : x = flip p.1
  · obtain ⟨gate,listed,valid⟩ := safe.gate
    have inScope : p.2 ∈ f.flatten := List.mem_flatten.mpr ⟨gate,listed,(pairRow_exact.mp valid).2.1⟩
    simpa [Folding.identify,replaced] using inScope
  · have inScope : x ∈ f.flatten := List.mem_flatten.mpr ⟨old,(Folding.mem_outside.mp oldIn).1,xIn⟩
    simpa [Folding.identify,replaced] using inScope

theorem project_drops_name {f : CNF Nat} {p : Pivot} (safe : Safe f p) : p.1.1 ∉ (project f p).vars := by
  intro got
  obtain ⟨r,used,sig,lit⟩ := CNF.mem_vars.mp got
  obtain ⟨old,before,rfl⟩ := List.mem_map.mp used
  have absent := (Folding.mem_outside.mp before).2
  obtain ⟨l,seen,equal⟩ := List.mem_map.mp lit
  by_cases same : l = flip p.1
  · exact safe.different (by simpa [Folding.identify,same] using (congrArg Prod.fst equal).symm)
  · have name : l.1 = p.1.1 := by simpa [Folding.identify,same] using congrArg Prod.fst equal
    have ne : p.1 ≠ l := fun eq => absent (eq.symm ▸ seen)
    exact same (same_name name.symm ne)

theorem project_decreases {f : CNF Nat} {p : Pivot} (safe : Safe f p) : (project f p).length < f.length := by
  obtain ⟨gate,used,valid⟩ := safe.gate
  have sub : (Folding.outside f p.1).Sublist f := List.filter_sublist
  have strict : (Folding.outside f p.1).length < f.length := by
    by_contra! no
    have eq := sub.eq_of_length (le_antisymm sub.length_le no)
    have included : gate ∈ Folding.outside f p.1 := by rwa [eq]
    exact (Folding.mem_outside.mp included).2 (pairRow_exact.mp valid).1
  simpa [project,Folding.fold] using strict

def step (f : CNF Nat) : CNF Nat := (choose f).elim f (project f)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : choose f with
  | none => simp [step,h]
  | some p => simpa [step,h] using project_sat (choose_safe h)

theorem step_decreases (f : CNF Nat) (h : step f ≠ f) : (step f).length < f.length := by
  cases found : choose f with
  | none => exact (h (by simp [step,found])).elim
  | some p => simpa [step,found] using project_decreases (choose_safe found)

def close (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem rounds_sat (f : CNF Nat) (k : Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',step_sat,ih]

theorem rounds_shape (f : CNF Nat) (k : Nat) :
    ((step^[k] f).map List.length).Sublist (f.map List.length) ∧ (step^[k] f).flatten ⊆ f.flatten := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _,fun _ h => h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases h : choose (step^[k] f) with
    | none => simpa [step,h] using ih
    | some p =>
      simp only [step,h,Option.elim_some]
      exact ⟨(project_widths _ _).trans ih.1, fun _ used => ih.2 (project_labels (choose_safe h) used)⟩

private theorem fixed_after (f : CNF Nat) (k : Nat) (cap : f.length ≤ k) : step (step^[k] f) = step^[k] f := by
  induction k generalizing f with
  | zero =>
    change step f = f
    by_contra h
    have strict := step_decreases f h
    omega
  | succ k ih =>
    by_cases fixed : step f = f
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((step_decreases f fixed).trans_le cap))

theorem close_fixed (f : CNF Nat) : step (close f) = close f := fixed_after f f.length le_rfl

def tidy (f : CNF Nat) : CNF Nat := HornPair.clean (f.filter (fun r => !SignedPropagationSubstitution.tautology r))

theorem tidy_eval (f : CNF Nat) (a : Nat → Bool) : (tidy f).eval a = f.eval a := by
  rw [tidy,HornPair.clean_eval,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro valid r hr
    cases tau : SignedPropagationSubstitution.tautology r with
    | true => exact SignedPropagationSubstitution.tautology_true r a tau
    | false => exact valid r (List.mem_filter.mpr ⟨hr,by simp [tau]⟩)
  · intro all r used
    exact all r (List.mem_filter.mp used).1

def binaryCore (f : CNF Nat) : CNF Nat := tidy (close f)

theorem binaryCore_sat (f : CNF Nat) : (binaryCore f).Satisfiable ↔ f.Satisfiable := by
  exact (exists_congr (fun a => by rw [binaryCore,tidy_eval,close])).trans (rounds_sat f f.length)

theorem tight_budget_projection {f : CNF Nat} {t : Folding.Pivot Signal}
    (valid : Folding.Valid (prepare f).1 t) :
    (project f (recover t)).Satisfiable ↔
      Packing.Within (Folding.fold (prepare f).1 t) ((prepare f).2 - 1) := by
  have safe := recover_safe valid
  obtain ⟨r,used,gate⟩ := safe.gate
  have center := (pairRow_exact.mp gate).1
  have listed := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,(recover t).1.2,center⟩)
  have positive : 1 ≤ (prepare f).2 := by
    change 1 ≤ f.distinctVars.length
    cases names : f.distinctVars with
    | nil => simp [names] at listed
    | cons _ _ => simp
  exact (project_sat safe).trans ((prepare_exact f).trans
    ((Folding.fold_exact valid (prepare f).2).trans (and_iff_right positive)))

def attempt (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then TwoTerminal.finishBinary (binaryCore f) else some false

theorem attempt_exact (f : CNF Nat) {b : Bool} (found : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  have check : f.all (fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [List.all_eq_true]
  by_cases well : f.all (fun r => decide (r.length ≤ 3)) = true
  · rw [attempt,ite_eq_left well] at found
    change b = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    exact (TwoTerminal.finishBinary_sound found).trans ((binaryCore_sat f).trans (and_iff_right (check.mp well)).symm)
  · rw [attempt,ite_eq_right well] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true,false_iff]
    exact fun yes => well (check.mpr yes.1)

end CanonicalResidual.GuardSupport.SourceProjection

#print axioms CanonicalResidual.GuardSupport.SourceProjection.attempt_exact
