import ResidualPairCoveredErasePhases
import ResidualPairUniversalEraseClosure

namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL
open PairProjection (outsideRows)
open UniformAutarky (erase erase_sublist mem_erase)

set_option maxHeartbeats 810000

def pick (f : CNF Nat) : Option (Nat × Nat) := (PairUniversalErase.pairs f).find? (fun p => safe (f,p))

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun p => outsideRows (f,p))

def closure (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem pick_sound {f : CNF Nat} {p : Nat × Nat} (found : pick f = some p) :
    p.1 ∈ f.vars ∧ p.2 ∈ f.vars ∧ safe (f,p) = true := by
  obtain ⟨hu,hv⟩ := PairUniversalErase.mem_pairs.mp (List.mem_of_find?_eq_some found)
  exact ⟨hu,hv,List.find?_some (p := fun t : Nat × Nat => safe (f,t)) found⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ ∀ u ∈ f.vars, ∀ v ∈ f.vars, safe (f,(u,v)) = false := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro no u hu v hv
    exact Bool.eq_false_of_not_eq_true (no (u,v) (PairUniversalErase.mem_pairs.mpr ⟨hu,hv⟩))
  · intro no p hp
    obtain ⟨u,v⟩ := p
    obtain ⟨hu,hv⟩ := PairUniversalErase.mem_pairs.mp hp
    simp [no u hu v hv]

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases h : pick f with
  | none => simp [step,h]
  | some p => simpa only [step,h,Option.elim_some,PairUniversalErase.outside_eq_erase] using erase_sublist [p.1,p.2] f

theorem rounds_sublist (f : CNF Nat) (n : Nat) : ((step^[n]) f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem step_drops {f : CNF Nat} {p : Nat × Nat} (found : pick f = some p) : (step f).length < f.length := by
  apply lt_of_le_of_ne (step_sublist f).length_le
  intro lengthEq
  have same := (step_sublist f).eq_of_length lengthEq
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (pick_sound found).1
  have stays : r ∈ step f := same.symm ▸ hr
  rw [step,found,Option.elim_some,PairUniversalErase.outside_eq_erase] at stays
  exact (mem_erase.mp stays).2 (p.1,b) used (by simp)

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) : pick ((step^[n]) f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    cases h : pick f with
    | none => rfl
    | some p => have impossible := step_drops h; omega
  | succ n ih =>
    cases h : pick f with
    | none =>
      have same : step f = f := by simp [step,h]
      rw [Function.iterate_fixed same]
      exact h
    | some p =>
      have shorter := step_drops h
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem closure_stable (f : CNF Nat) : pick (closure f) = none := fixed_after f.length f le_rfl

inductive Run (f : CNF Nat) : CNF Nat → Prop where
  | initial : Run f f
  | next {g : CNF Nat} (prior : Run f g) (p : Nat × Nat) (ready : safe (g,p) = true) : Run f (erase [p.1,p.2] g)

theorem rounds_run (f : CNF Nat) (n : Nat) : Run f ((step^[n]) f) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := (step^[n]) f
    change Run f (step g)
    cases h : pick g with
    | none => simpa only [step,h,Option.elim_none] using ih
    | some p =>
      rw [step,h,Option.elim_some,PairUniversalErase.outside_eq_erase]
      exact .next ih p (pick_sound h).2.2

private theorem erase_absent {ds : List Nat} {f : CNF Nat} (away : ∀ v ∈ ds,v ∉ f.vars) : erase ds f = f := by
  apply List.filter_eq_self.mpr
  intro r hr
  have clear : UniformAutarky.touches ds r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro touch
    obtain ⟨l,hl,hv⟩ := (UniformAutarky.touches_iff ..).mp touch
    exact away l.1 (List.mem_toFinset.mp hv) (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩)
  simp [clear]

theorem run_has_scope {f g : CNF Nat} (run : Run f g) : ∃ ds,g = erase ds f := by
  induction run with
  | initial => exact ⟨[],(erase_absent (fun _ h => (List.not_mem_nil h).elim)).symm⟩
  | next _ p _ ih =>
    obtain ⟨prior,rfl⟩ := ih
    exact ⟨prior ++ [p.1,p.2],(CoveredPivot.erase_append prior [p.1,p.2] f).symm⟩

theorem run_lifts {f g : CNF Nat} (run : Run f g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ g.vars,b v = a v := by
  induction run generalizing a with
  | initial =>
    refine ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,?_⟩
    rintro ⟨b,yes,agree⟩
    exact (CNF.eval_congr agree).symm.trans yes
  | @next current prior p ready ih =>
    have eq := PairUniversalErase.outside_eq_erase (current,p)
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨b,agree,model⟩ := (outside_exact ready a).mp (eq.symm ▸ h)
      obtain ⟨c,original,keep⟩ := (ih b).mp model
      refine ⟨c,original,?_⟩
      intro v hv
      obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp hv
      have left := mem_erase.mp hr
      have no := left.2 (v,bit) used
      exact (keep v (CNF.mem_vars.mpr ⟨r,left.1,bit,used⟩)).trans
        (agree v (fun e => no (by simp [e])) (fun e => no (by simp [e])))
    · rintro ⟨b,yes,agree⟩
      have previous := (ih b).mpr ⟨b,yes,fun _ _ => rfl⟩
      have projected := (outside_exact ready b).mpr ⟨b,fun _ _ _ => rfl,previous⟩
      exact (CNF.eval_congr agree).symm.trans (eq ▸ projected)

theorem run_stable_factor {f g terminal : CNF Nat} {ds : List Nat} (run : Run f g)
    (fixed : pick terminal = none) (source : terminal = erase ds f) : terminal = erase ds g := by
  induction run with
  | initial => exact source
  | next _ p ready ih =>
    have still : safe (terminal,p) = true := ih.symm ▸ safe_after_erasing ds ready
    have none := (pick_none_iff terminal).mp fixed
    have leftGone : p.1 ∉ terminal.vars := by
      intro left
      by_cases right : p.2 ∈ terminal.vars
      · exact Bool.false_ne_true ((none p.1 left p.2 right).symm.trans still)
      · exact Bool.false_ne_true ((none p.1 left p.1 left).symm.trans (safe_right_absent right still))
    have rightGone : p.2 ∉ terminal.vars := by
      intro right
      exact Bool.false_ne_true ((none p.2 right p.2 right).symm.trans (safe_left_absent leftGone still))
    have gone : ∀ v ∈ [p.1,p.2],v ∉ terminal.vars := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      exact hv.elim (fun eq => eq.symm ▸ leftGone) (fun eq => eq.symm ▸ rightGone)
    calc
      terminal = erase [p.1,p.2] terminal := (erase_absent gone).symm
      _ = erase [p.1,p.2] (erase ds _) := congrArg (erase [p.1,p.2]) ih
      _ = erase ds (erase [p.1,p.2] _) := CoveredPivot.erase_comm _ _ _

theorem stable_terminal_unique {f g : CNF Nat} (run : Run f g) (fixed : pick g = none) : g = closure f := by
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

private theorem absolute_run (f : CNF Nat) (n : Nat) : Run f ((PairUniversalErase.step^[n]) f) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := (PairUniversalErase.step^[n]) f
    change Run f (PairUniversalErase.step g)
    cases h : PairUniversalErase.pick g with
    | none => simpa only [PairUniversalErase.step,h,Option.elim_none] using ih
    | some p =>
      rw [PairUniversalErase.step,h,Option.elim_some,PairUniversalErase.outside_eq_erase]
      exact .next ih p (unconditional_safe (PairUniversalErase.pick_sound h).2.2)

theorem closure_sublist_absolute (f : CNF Nat) : (closure f).Sublist (PairUniversalErase.closure f) := by
  obtain ⟨ds,scope⟩ := run_has_scope (rounds_run f f.length)
  have factor := run_stable_factor (absolute_run f f.length) (closure_stable f) scope
  rw [factor]
  exact erase_sublist _ _

end CanonicalResidual.PairCoveredErase
