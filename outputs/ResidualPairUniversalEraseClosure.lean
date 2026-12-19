import ResidualPairUniversalErase

namespace CanonicalResidual.PairUniversalErase

open Cslib.Logic.PL
open PairProjection (outsideRows)

set_option maxHeartbeats 750000

def pairs (f : CNF Nat) : List (Nat × Nat) :=
  f.distinctVars.flatMap fun u => f.distinctVars.map (u, ·)

def pick (f : CNF Nat) : Option (Nat × Nat) := (pairs f).find? (fun p => safe (f,p))

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun p => outsideRows (f,p))

def closure (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem mem_pairs {f : CNF Nat} {p : Nat × Nat} : p ∈ pairs f ↔ p.1 ∈ f.vars ∧ p.2 ∈ f.vars := by
  rcases p with ⟨u,v⟩
  simp [pairs,List.mem_flatMap,List.mem_map,CNF.mem_distinctVars]

theorem pick_sound {f : CNF Nat} {p : Nat × Nat} (found : pick f = some p) :
    p.1 ∈ f.vars ∧ p.2 ∈ f.vars ∧ safe (f,p) = true := by
  obtain ⟨hu,hv⟩ := mem_pairs.mp (List.mem_of_find?_eq_some found)
  exact ⟨hu,hv,List.find?_some (p := fun t : Nat × Nat => safe (f,t)) found⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ ∀ u ∈ f.vars, ∀ v ∈ f.vars,safe (f,(u,v)) = false := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro none u hu v hv
    exact Bool.eq_false_of_not_eq_true (none (u,v) (mem_pairs.mpr ⟨hu,hv⟩))
  · intro none p hp
    obtain ⟨u,v⟩ := p
    obtain ⟨hu,hv⟩ := mem_pairs.mp hp
    simp [none u hu v hv]

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases h : pick f with
  | none => simp [step,h]
  | some p => simpa only [step,h,Option.elim_some,outside_eq_erase] using UniformAutarky.erase_sublist [p.1,p.2] f

theorem step_drops {f : CNF Nat} {p : Nat × Nat} (found : pick f = some p) : (step f).length < f.length := by
  apply lt_of_le_of_ne (step_sublist f).length_le
  intro lengthEq
  have same := (step_sublist f).eq_of_length lengthEq
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (pick_sound found).1
  have stays : r ∈ step f := same.symm ▸ hr
  rw [step,found,Option.elim_some,outside_eq_erase] at stays
  exact (UniformAutarky.mem_erase.mp stays).2 (p.1,b) used (by simp)

theorem rounds_sublist (f : CNF Nat) (n : Nat) : ((step^[n]) f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

private theorem step_lifts (f : CNF Nat) (a : Nat → Bool) (yes : (step f).eval a = true) :
    ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (step f).vars,b v = a v := by
  cases h : pick f with
  | none => exact ⟨a,by simpa [step,h] using yes,fun _ _ => rfl⟩
  | some p =>
    have changed : step f = outsideRows (f,p) := by simp [step,h]
    have projected := (outside_exact (pick_sound h).2.2 a).mp (changed ▸ yes)
    obtain ⟨b,old,model⟩ := projected
    refine ⟨b,model,?_⟩
    intro v hv
    obtain ⟨r,hr,bit,hit⟩ := CNF.mem_vars.mp hv
    rw [changed,outside_eq_erase] at hr
    have down := (UniformAutarky.mem_erase.mp hr).2 (v,bit) hit
    exact old v (fun same => down (by simp [same])) (fun same => down (by simp [same]))

theorem rounds_exact (f : CNF Nat) (n : Nat) (a : Nat → Bool) :
    ((step^[n]) f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ ((step^[n]) f).vars,b v = a v := by
  constructor
  · intro yes
    induction n generalizing f a with
    | zero => exact ⟨a,yes,fun _ _ => rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at yes ⊢
      obtain ⟨b,model,agree⟩ := ih (step f) a yes
      obtain ⟨c,original,keep⟩ := step_lifts f b model
      refine ⟨c,original,fun v hv => (keep v ?_).trans (agree v hv)⟩
      obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp hv
      exact CNF.mem_vars.mpr ⟨r,(rounds_sublist (step f) n).subset hr,bit,lit⟩
  · rintro ⟨b,model,agree⟩
    have same : ((step^[n]) f).eval b = ((step^[n]) f).eval a := CNF.eval_congr agree
    rw [← same]
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model _ ((rounds_sublist f n).subset hr))

theorem closure_exact (f : CNF Nat) (a : Nat → Bool) :
    (closure f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (closure f).vars,b v = a v :=
  rounds_exact f f.length a

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (closure_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(closure_exact f a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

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

end CanonicalResidual.PairUniversalErase
