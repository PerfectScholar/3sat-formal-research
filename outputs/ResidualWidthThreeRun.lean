import ResidualWidthThreeProjection
import ResidualConsequenceClosure

namespace CanonicalResidual.WidthThreeProjection

open Cslib.Logic.PL

def pick (f : CNF Nat) : Option Nat := f.distinctVars.find? fun v => accepts (f,v)

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => candidate (f,v))

def close (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem picked {f : CNF Nat} {v : Nat} (h : pick f = some v) : v ∈ f.vars ∧ accepts (f,v) = true :=
  ⟨CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h),List.find?_some (p := fun v => accepts (f,v)) h⟩

theorem step_literals (f : CNF Nat) : (step f).flatten ⊆ f.flatten := by
  intro l hl
  cases h : pick f with
  | none => simpa [step,h] using hl
  | some v => exact (candidate_scope (f,v) (by simpa [step,h] using hl)).1

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,hs,used⟩ := List.mem_flatten.mp (step_literals f (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact CNF.mem_vars.mpr ⟨s,hs,b,used⟩

theorem step_absent {f : CNF Nat} {v : Nat} (h : pick f = some v) : v ∉ (step f).vars := by
  intro used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have found : (v,b) ∈ (candidate (f,v)).flatten := by
    simpa [step,h] using (List.mem_flatten.mpr ⟨r,hr,hl⟩ : (v,b) ∈ (step f).flatten)
  exact (candidate_scope (f,v) found).2 rfl

theorem step_decreases {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    (step f).distinctVars.length < f.distinctVars.length := by
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx => List.mem_toFinset.mpr (step_vars f (List.mem_toFinset.mp hx)),?_⟩
  intro eq
  exact step_absent h (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr (picked h).1))

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step f).vars, b v = a v) ∧ f.eval b = true := by
  cases h : pick f with
  | none =>
    simp only [step,h,Option.elim_none]
    exact ⟨fun good => ⟨a,fun _ _ => rfl,good⟩,fun ⟨_,same,good⟩ => (CNF.eval_congr same).symm.trans good⟩
  | some v =>
    constructor
    · intro good
      obtain ⟨b,model⟩ := (candidate_exact (f,v) a).mp (by simpa [step,h] using good)
      refine ⟨Function.update a v b,?_,model⟩
      intro w hw
      have away : w ≠ v := fun eq => step_absent h (eq ▸ hw)
      exact Function.update_of_ne away _ _
    · rintro ⟨b,same,model⟩
      apply (CNF.eval_congr same).symm.trans
      simpa [step,h] using (candidate_exact (f,v) b).mpr ⟨b v,by simpa only [Function.update_eq_self] using model⟩

theorem rounds_exact (f : CNF Nat) (k : Nat) (a : Nat → Bool) :
    (step^[k] f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step^[k] f).vars, b v = a v) ∧ f.eval b = true := by
  induction k generalizing a with
  | zero => exact ⟨fun good => ⟨a,fun _ _ => rfl,good⟩,fun ⟨_,same,good⟩ => (CNF.eval_congr same).symm.trans good⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro good
      obtain ⟨b,same,model⟩ := (step_exact _ a).mp good
      obtain ⟨c,old,ok⟩ := (ih b).mp model
      exact ⟨c,fun v hv => (old v (step_vars _ hv)).trans (same v hv),ok⟩
    · rintro ⟨b,same,model⟩
      exact (step_exact _ a).mpr ⟨b,same,(ih b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,good⟩ := (rounds_exact f _ a).mp h
    exact ⟨b,good⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(rounds_exact f _ a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

private theorem fixed_after (f : CNF Nat) (n : Nat) (enough : f.distinctVars.length ≤ n) : pick (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    cases found : pick f with
    | none => rfl
    | some v => have := step_decreases found; omega
  | succ n ih =>
    cases found : pick f with
    | none =>
      rw [Function.iterate_fixed (show step f = f by simp [step,found])]
      exact found
    | some v =>
      rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_decreases found; omega)

theorem close_fixed (f : CNF Nat) : pick (close f) = none := fixed_after _ _ le_rfl

theorem rounds_shape (f : CNF Nat) (k : Nat) : let g := step^[k] f
    g.flatten ⊆ f.flatten ∧ (g = f ∨ (g.Nodup ∧ ∀ r ∈ g, r.length ≤ 3)) := by
  induction k with
  | zero => exact ⟨fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[k] f
    have prior : g.flatten ⊆ f.flatten := ih.1
    refine ⟨fun _ used => prior (step_literals g used),?_⟩
    change step g = f ∨ ((step g).Nodup ∧ ∀ r ∈ step g, r.length ≤ 3)
    cases h : pick g with
    | none =>
      rw [show step g = g by simp [step,h]]
      exact ih.2
    | some v =>
      rw [show step g = candidate (g,v) by simp [step,h]]
      exact Or.inr ⟨candidate_nodup (g,v),accepts_exact.mp (picked h).2⟩

def inventory (n : Nat) : Nat := 1 + n*(1+n*(1+n))

theorem shortWords_count (ls : List (Literal Nat)) :
    (ConsequenceClosure.shortWords ls 3).length = inventory ls.length := by
  rw [ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ]
  simp [inventory,ConsequenceClosure.shortWords]

theorem rounds_count (f : CNF Nat) (k : Nat) : (step^[k] f).length ≤ f.length + inventory f.flatten.length := by
  obtain ⟨labels,same | ⟨unique,wide⟩⟩ := rounds_shape f k
  · rw [same]
    exact Nat.le_add_right ..
  · have subset : (step^[k] f) ⊆ ConsequenceClosure.shortWords f.flatten 3 := by
      intro r hr
      exact ConsequenceClosure.mem_shortWords.mpr ⟨wide r hr,fun l hl => labels (List.mem_flatten.mpr ⟨r,hr,hl⟩)⟩
    have count := unique.length_le_of_subset subset
    rw [shortWords_count] at count
    exact count.trans (Nat.le_add_left ..)

end CanonicalResidual.WidthThreeProjection

#print axioms CanonicalResidual.WidthThreeProjection.rounds_exact
#print axioms CanonicalResidual.WidthThreeProjection.rounds_count
