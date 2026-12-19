import ResidualIncidenceSaturatedRelativeScope

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (clean clean_eval earlyResidual early_residual_correct early_residual_width)

set_option maxHeartbeats 850000
set_option maxRecDepth 10500

abbrev State := CNF Nat × Bool

def normalize (f : CNF Nat) : CNF Nat := (clean f).dedup

theorem normalize_eval (f : CNF Nat) (a : Nat → Bool) : (normalize f).eval a = f.eval a := by
  have same : (normalize f).eval a = (clean f).eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,normalize,List.mem_dedup]
  exact same.trans (clean_eval f a)

theorem normalize_scope (f : CNF Nat) : (normalize f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  have inClean : r ∈ clean f := List.mem_dedup.mp hr
  rw [clean] at inClean
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inClean
  exact CNF.mem_vars.mpr ⟨s,(List.mem_filter.mp hs).1,b,List.mem_dedup.mp lit⟩

theorem normalize_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ normalize f,r.length ≤ 3 := by
  intro r hr
  have inClean : r ∈ clean f := List.mem_dedup.mp hr
  rw [clean] at inClean
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inClean
  exact (List.dedup_sublist s).length_le.trans (width s (List.mem_filter.mp hs).1)

private theorem normalize_count (f : CNF Nat) : (normalize f).distinctVars.length ≤ f.distinctVars.length :=
  (CNF.nodup_distinctVars _).length_le_of_subset
    (fun _ h => CNF.mem_distinctVars.mpr (normalize_scope f (CNF.mem_distinctVars.mp h)))

private theorem project_of_same_eval {f g : CNF Nat} (same : ∀ a : Nat → Bool,g.eval a = f.eval a)
    (a : Nat → Bool) : g.eval a = true ↔ Projects f g.vars a := by
  constructor
  · intro yes
    exact ⟨a,(same a).symm.trans yes,fun _ _ => rfl⟩
  · rintro ⟨b,yes,agree⟩
    exact (CNF.eval_congr agree).symm.trans ((same b).trans yes)

private theorem project_trans {f g h : CNF Nat} (scope : h.vars ⊆ g.vars)
    (fromG : ∀ a : Nat → Bool, g.eval a = true ↔ Projects f g.vars a)
    (fromH : ∀ a : Nat → Bool, h.eval a = true ↔ Projects g h.vars a) (a : Nat → Bool) :
    h.eval a = true ↔ Projects f h.vars a := by
  constructor
  · intro yes
    obtain ⟨b,model,keep⟩ := (fromH a).mp yes
    obtain ⟨c,truth,agree⟩ := (fromG b).mp model
    exact ⟨c,truth,fun v hv => (agree v (scope hv)).trans (keep v hv)⟩
  · rintro ⟨b,truth,keep⟩
    exact (fromH a).mpr ⟨b,(fromG b).mpr ⟨b,truth,fun _ _ => rfl⟩,keep⟩

def advance (s : State) : State :=
  if s.2 then s
  else if NAE.SharedSelectors.widthCheck s.1 then
    match reduce s.1 with
    | none => (s.1,true)
    | some g => (normalize g,false)
  else (s.1,true)

theorem advance_halted {s : State} (done : s.2 = true) : advance s = s := by
  simp [advance,done]

private theorem advance_cases (s : State) :
    (advance s).1 = s.1 ∨ ∃ g, reduce s.1 = some g ∧ (advance s).1 = normalize g ∧
      ∀ r ∈ s.1,r.length ≤ 3 := by
  by_cases done : s.2 = true
  · exact Or.inl (congrArg Prod.fst (advance_halted done))
  · by_cases width : NAE.SharedSelectors.widthCheck s.1 = true
    · cases result : reduce s.1
      · exact Or.inl (by simp [advance,done,width,result])
      · rename_i g
        exact Or.inr ⟨g,rfl,by simp [advance,done,width,result],(width_iff _).mp width⟩
    · exact Or.inl (by simp [advance,done,width])

theorem advance_scope (s : State) : (advance s).1.vars ⊆ s.1.vars := by
  rcases advance_cases s with same | ⟨g,got,output,_⟩
  · rw [same]
  · rw [output]
    exact fun _ seen => reduce_scope got (normalize_scope g seen)

theorem advance_shape (s : State) : (advance s).1 = s.1 ∨
    ((advance s).1.Nodup ∧ ∀ r ∈ (advance s).1,r.length ≤ 3) := by
  rcases advance_cases s with same | ⟨g,got,output,width⟩
  · exact Or.inl same
  · rw [output]
    exact Or.inr ⟨List.nodup_dedup _,normalize_width (reduce_width got width)⟩

theorem advance_width (s : State) (width : ∀ r ∈ s.1,r.length ≤ 3) :
    ∀ r ∈ (advance s).1,r.length ≤ 3 := by
  rcases advance_shape s with eq | shape
  · rw [eq]
    exact width
  · exact shape.2

theorem advance_projects (s : State) (a : Nat → Bool) :
    (advance s).1.eval a = true ↔ Projects s.1 (advance s).1.vars a := by
  rcases advance_cases s with same | ⟨g,got,output,_⟩
  · rw [same]
    exact project_of_same_eval (fun _ => rfl) a
  · rw [output]
    exact project_trans (normalize_scope g) (reduce_projects got)
      (project_of_same_eval (normalize_eval g)) a

theorem advance_preserves_checked_halt (s : State)
    (valid : s.2 = true → reduce s.1 = none)
    (width : ∀ r ∈ s.1,r.length ≤ 3) :
    (advance s).2 = true → reduce (advance s).1 = none := by
  by_cases done : s.2 = true
  · rw [advance_halted done]
    exact valid
  · cases accepted : reduce s.1 <;>
      simp [advance,done,(width_iff _).mpr width,accepted]

def run (f : CNF Nat) (n : Nat) : State := advance^[n] (f,false)

theorem run_snapshot (f : CNF Nat) (n : Nat) :
    (run f n).1.vars ⊆ f.vars ∧
      ((run f n).1 = f ∨ ((run f n).1.Nodup ∧ ∀ r ∈ (run f n).1,r.length ≤ 3)) := by
  induction n with
  | zero => exact ⟨fun _ hv => hv,Or.inl rfl⟩
  | succ n ih =>
    simp only [run,Function.iterate_succ_apply']
    change (advance (run f n)).1.vars ⊆ f.vars ∧
      ((advance (run f n)).1 = f ∨ ((advance (run f n)).1.Nodup ∧ ∀ r ∈ (advance (run f n)).1,r.length ≤ 3))
    refine ⟨fun _ seen => ih.1 (advance_scope _ seen),?_⟩
    rcases advance_shape (run f n) with same | changed
    · rw [same]
      exact ih.2
    · exact Or.inr changed

theorem run_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (n : Nat) :
    ∀ r ∈ (run f n).1,r.length ≤ 3 := by
  rcases (run_snapshot f n).2 with eq | checked
  · rwa [eq]
  · exact checked.2

theorem run_projects (f : CNF Nat) (n : Nat) (a : Nat → Bool) :
    (run f n).1.eval a = true ↔ Projects f (run f n).1.vars a := by
  induction n generalizing a with
  | zero => exact project_of_same_eval (fun _ => rfl) a
  | succ n ih =>
    simp only [run,Function.iterate_succ_apply']
    change (advance (run f n)).1.eval a = true ↔ Projects f (advance (run f n)).1.vars a
    exact project_trans (advance_scope (run f n)) ih (advance_projects (run f n)) a

theorem run_checked_halt {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (n : Nat) :
    (run f n).2 = true → reduce (run f n).1 = none := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run,Function.iterate_succ_apply']
    exact advance_preserves_checked_halt (run f n) ih (run_width width n)

theorem halt_by_variable_budget {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (n : Nat) (enough : f.distinctVars.length < 2*n) : (run f n).2 = true := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [run,Function.iterate_succ_apply]
    have narrow := (width_iff _).mpr width
    cases accepted : reduce f
    · have first : advance (f,false) = (f,true) := by simp [advance,accepted,narrow]
      rw [first,Function.iterate_fixed (advance_halted (s := (f,true)) rfl)]
    · rename_i g
      have first : advance (f,false) = (normalize g,false) := by simp [advance,accepted,narrow]
      rw [first]
      have bg := reduce_progress accepted
      have clips := normalize_count g
      exact ih (normalize_width (reduce_width accepted width)) (by omega)

def sweep (f : CNF Nat) : CNF Nat := (run f (f.distinctVars.length+1)).1

theorem sweep_fixed {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : reduce (sweep f) = none := by
  exact run_checked_halt width _ (halt_by_variable_budget width _ (by omega))

theorem sweep_projects (f : CNF Nat) (a : Nat → Bool) :
    (sweep f).eval a = true ↔ Projects f (sweep f).vars a := run_projects f _ a

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := (sweep_projects f a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(sweep_projects f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem sweep_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ sweep f,r.length ≤ 3 := run_width width _

def sourceSweep (f : CNF Nat) : CNF Nat := sweep (earlyResidual f)

theorem source_sweep_fixed (f : CNF Nat) : reduce (sourceSweep f) = none :=
  sweep_fixed (early_residual_width f)

theorem source_sweep_width (f : CNF Nat) : ∀ r ∈ sourceSweep f,r.length ≤ 3 :=
  sweep_width (early_residual_width f)

theorem source_sweep_sat (f : CNF Nat) : (sourceSweep f).Satisfiable ↔ f ∈ ThreeSAT :=
  (sweep_sat _).trans (early_residual_correct f)

theorem source_sweep_three (f : CNF Nat) : sourceSweep f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (and_iff_right (source_sweep_width f)).trans (source_sweep_sat f)

end CanonicalResidual.IncidenceSaturated.Relative.Rounds
