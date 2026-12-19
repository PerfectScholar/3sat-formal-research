import ResidualCoveredPivot

namespace CanonicalResidual.CoveredPivot

open Cslib.Logic.PL
open UniformAutarky (erase mem_erase erase_sublist)

set_option maxHeartbeats 680000

def candidates (f : CNF Nat) : List Nat := f.distinctVars.filter (safe f)

def step (f : CNF Nat) : CNF Nat := erase (candidates f) f

def closure (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem erase_append (left right : List Nat) (f : CNF Nat) : erase (left ++ right) f = erase right (erase left f) := by
  unfold UniformAutarky.erase
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  have split : UniformAutarky.touches (left ++ right) r =
      (UniformAutarky.touches right r || UniformAutarky.touches left r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [UniformAutarky.touches_iff,Bool.or_eq_true,List.toFinset_append,Finset.mem_union]
    constructor
    · rintro ⟨l,used,h | h⟩
      · exact .inr ⟨l,used,h⟩
      · exact .inl ⟨l,used,h⟩
    · rintro (⟨l,used,h⟩ | ⟨l,used,h⟩)
      · exact ⟨l,used,.inr h⟩
      · exact ⟨l,used,.inl h⟩
  rw [split]
  cases UniformAutarky.touches left r <;> cases UniformAutarky.touches right r <;> rfl

theorem erase_comm (left right : List Nat) (f : CNF Nat) : erase left (erase right f) = erase right (erase left f) := by
  simp only [UniformAutarky.erase,List.filter_filter,Bool.and_comm]

private theorem erase_absent {ds : List Nat} {f : CNF Nat} (away : ∀ v ∈ ds,v ∉ f.vars) : erase ds f = f := by
  apply List.filter_eq_self.mpr
  intro r hr
  have clear : UniformAutarky.touches ds r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro touch
    obtain ⟨l,hl,hv⟩ := (UniformAutarky.touches_iff ..).mp touch
    exact away l.1 (List.mem_toFinset.mp hv) (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩)
  simp [clear]

private theorem erase_lifts {f : CNF Nat} {ds : List Nat} (cert : ∀ v ∈ ds,safe f v = true)
    {a : Nat → Bool} (model : (erase ds f).eval a = true) :
    ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∉ ds,b v = a v := by
  induction ds generalizing f a with
  | nil =>
    have same : erase [] f = f := erase_absent (fun _ h => (List.not_mem_nil h).elim)
    exact ⟨a,same ▸ model,fun _ _ => rfl⟩
  | cons v tail ih =>
    change (erase ([v] ++ tail) f).eval a = true at model
    rw [erase_append] at model
    have ready : ∀ w ∈ tail,safe (erase [v] f) w = true :=
      fun w hw => safe_after_erasing [v] (cert w (List.mem_cons_of_mem _ hw))
    obtain ⟨b,body,agree⟩ := ih ready model
    obtain ⟨bit,source⟩ := (erase_single_exact (cert v List.mem_cons_self) b).mp body
    refine ⟨LocalWitnessRepair.overwrite b v bit,source,?_⟩
    intro w outside
    simp only [List.mem_cons,not_or] at outside
    simpa [LocalWitnessRepair.overwrite,outside.1] using agree w outside.2

theorem batch_exact {f : CNF Nat} {ds : List Nat} (cert : ∀ v ∈ ds,safe f v = true) (a : Nat → Bool) :
    (erase ds f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∉ ds,b v = a v := by
  refine ⟨erase_lifts cert,?_⟩
  rintro ⟨b,yes,agree⟩
  rw [← SilentPivot.erase_agrees agree]
  exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp yes _ (mem_erase.mp hr).1)

theorem mem_candidates {f : CNF Nat} {v : Nat} : v ∈ candidates f ↔ v ∈ f.vars ∧ safe f v = true := by
  simp [candidates,CNF.mem_distinctVars]

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := erase_sublist _ _

theorem rounds_sublist (f : CNF Nat) (n : Nat) : ((step^[n]) f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem step_drops {f : CNF Nat} (selected : candidates f ≠ []) : (step f).length < f.length := by
  apply lt_of_le_of_ne (step_sublist f).length_le
  intro sameSize
  have same := (step_sublist f).eq_of_length sameSize
  obtain ⟨v,chosen⟩ := List.exists_mem_of_ne_nil _ selected
  obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp (mem_candidates.mp chosen).1
  have kept : r ∈ step f := same.symm ▸ used
  exact ((mem_erase.mp kept).2 (v,b) hit) (List.mem_toFinset.mpr chosen)

private theorem fixed_after (n : Nat) (f : CNF Nat) (bound : f.length ≤ n) : candidates ((step^[n]) f) = [] := by
  induction n generalizing f with
  | zero =>
    change candidates f = []
    by_contra ne
    have drop := step_drops ne
    omega
  | succ n ih =>
    by_cases none : candidates f = []
    · have stable : step f = f := by
        rw [step,none]
        exact erase_absent (fun _ h => (List.not_mem_nil h).elim)
      rw [Function.iterate_fixed stable]
      exact none
    · have drop := step_drops none
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem closure_stable (f : CNF Nat) : candidates (closure f) = [] := fixed_after f.length f le_rfl

inductive Run (f : CNF Nat) : CNF Nat → Prop where
  | initial : Run f f
  | next {g : CNF Nat} (run : Run f g) (ds : List Nat) (ready : ∀ v ∈ ds,safe g v = true) : Run f (erase ds g)

theorem rounds_run (f : CNF Nat) (n : Nat) : Run f ((step^[n]) f) := by
  induction n with
  | zero => exact .initial
  | succ n ih => rw [Function.iterate_succ_apply']; exact .next ih _ (fun _ hv => (mem_candidates.mp hv).2)

theorem run_has_scope {f g : CNF Nat} (run : Run f g) : ∃ ds,g = erase ds f := by
  induction run with
  | initial => exact ⟨[],(erase_absent (fun _ h => (List.not_mem_nil h).elim)).symm⟩
  | next _ ds _ ih =>
    obtain ⟨prior,rfl⟩ := ih
    exact ⟨prior ++ ds,(erase_append prior ds f).symm⟩

theorem run_lifts {f g : CNF Nat} (run : Run f g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ g.vars,b v = a v := by
  induction run generalizing a with
  | initial =>
    refine ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,?_⟩
    rintro ⟨b,yes,agree⟩
    exact (CNF.eval_congr agree).symm.trans yes
  | next _ ds ready ih =>
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨b,gYes,gAgree⟩ := (batch_exact ready a).mp h
      obtain ⟨c,fYes,fAgree⟩ := (ih b).mp gYes
      refine ⟨c,fYes,?_⟩
      intro v hv
      obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp hv
      have remaining := mem_erase.mp hr
      exact (fAgree v (CNF.mem_vars.mpr ⟨r,remaining.1,bit,used⟩)).trans
        (gAgree v (fun hit => remaining.2 (v,bit) used (List.mem_toFinset.mpr hit)))
    · rintro ⟨b,fYes,agree⟩
      have gYes := (ih b).mpr ⟨b,fYes,fun _ _ => rfl⟩
      have erased := (batch_exact ready b).mpr ⟨b,gYes,fun _ _ => rfl⟩
      exact (CNF.eval_congr agree).symm.trans erased

theorem run_stable_factor {f g terminal : CNF Nat} {ds : List Nat} (run : Run f g)
    (fixed : candidates terminal = []) (source : terminal = erase ds f) : terminal = erase ds g := by
  induction run with
  | initial => exact source
  | next _ erased ready ih =>
    have away : ∀ v ∈ erased,v ∉ terminal.vars := by
      intro v chosen live
      have stayed := safe_after_erasing ds (ready v chosen)
      have would : v ∈ candidates terminal := mem_candidates.mpr ⟨live,ih.symm ▸ stayed⟩
      rw [fixed] at would
      exact List.not_mem_nil would
    calc
      terminal = erase erased terminal := (erase_absent away).symm
      _ = erase erased (erase ds _) := congrArg (erase erased) ih
      _ = erase ds (erase erased _) := erase_comm _ _ _

theorem stable_terminal_unique {f g : CNF Nat} (run : Run f g) (fixed : candidates g = []) : g = closure f := by
  have canonical := rounds_run f f.length
  obtain ⟨left,eqLeft⟩ := run_has_scope run
  obtain ⟨right,eqRight⟩ := run_has_scope canonical
  have more : g = erase left (closure f) := run_stable_factor canonical fixed eqLeft
  have less : closure f = erase right g := run_stable_factor run (closure_stable f) eqRight
  exact (more.symm ▸ erase_sublist left (closure f)).antisymm (less.symm ▸ erase_sublist right g)

theorem closure_exact (f : CNF Nat) (a : Nat → Bool) :
    (closure f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (closure f).vars,b v = a v :=
  run_lifts (rounds_run f f.length) a

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (closure_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(closure_exact f a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

private theorem silent_rounds_run (f : CNF Nat) (n : Nat) : Run f ((SilentPivot.step^[n]) f) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact .next ih _ (fun _ hv => silent_safe (SilentPivot.mem_candidates.mp hv).2)

theorem closure_sublist_silent (f : CNF Nat) : (closure f).Sublist (SilentPivot.closure f) := by
  obtain ⟨ds,scope⟩ := run_has_scope (rounds_run f f.length)
  have factored := run_stable_factor (silent_rounds_run f f.length) (closure_stable f) scope
  rw [factored]
  exact erase_sublist _ _

end CanonicalResidual.CoveredPivot
