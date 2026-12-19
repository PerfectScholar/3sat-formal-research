import ResidualNAESelectorMotif

namespace CanonicalResidual.LiteralSelector.NAEMotif

open Cslib.Logic.PL

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (contract f)

def reduce (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases found : pick f with
  | none => simp [step,found]
  | some w => simpa [step,found] using contract_sat (pick_valid found)

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  have h (k : Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step_sat _).trans ih
  exact h _

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ step f,r.length ≤ 3 := by
  cases found : pick f with
  | none => simpa [step,found] using width
  | some w => simpa [step,found] using contract_width (w := w) width

theorem reduce_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ reduce f,r.length ≤ 3 := by
  have h (k : Nat) : ∀ r ∈ step^[k] f,r.length ≤ 3 := by
    induction k with
    | zero => exact width
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_width ih
  exact h _

theorem step_shape (f : CNF Nat) :
    (step f).length ≤ f.length ∧ ((step f).map List.length).sum ≤ (f.map List.length).sum ∧
      (step f).vars ⊆ f.vars := by
  cases found : pick f with
  | none => simp [step,found]
  | some w =>
    obtain ⟨rows,lits⟩ := output_shape (p := (f,w.2.1.1)) (s := replacement w)
    exact ⟨by simpa [step,found,contract] using rows,by simpa [step,found,contract] using lits,
      fun v hz => (contract_scope (pick_valid found) v (by simpa [step,found] using hz)).1⟩

theorem rounds_shape (f : CNF Nat) (k : Nat) :
    let g := step^[k] f
    g.length ≤ f.length ∧ (g.map List.length).sum ≤ (f.map List.length).sum ∧ g.vars ⊆ f.vars := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl,fun _ h => h⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hs := step_shape (step^[k] f)
    exact ⟨hs.1.trans ih.1,hs.2.1.trans ih.2.1,fun _ h => ih.2.2 (hs.2.2 h)⟩

theorem pick_decreases {f : CNF Nat} {w : Witness} (found : pick f = some w) :
    (step f).distinctVars.length < f.distinctVars.length := by
  let v := w.2.1.1
  have checked := pick_valid found
  have active : v ∈ f.vars := (valid_names checked).2
  have subs : (v :: (step f).distinctVars) ⊆ f.distinctVars := by
    intro x hx
    apply CNF.mem_distinctVars.mpr
    rcases List.mem_cons.mp hx with rfl | later
    · exact active
    · exact (step_shape f).2.2 (CNF.mem_distinctVars.mp later)
  have distinct : (v :: (step f).distinctVars).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,CNF.nodup_distinctVars _⟩
    have seen : v ∈ (contract f w).vars := by simpa [step,found] using CNF.mem_distinctVars.mp h
    exact (contract_scope checked v seen).2 rfl
  have smaller := distinct.length_le_of_subset subs
  simp only [List.length_cons] at smaller
  omega

theorem reduce_stable (f : CNF Nat) : pick (reduce f) = none := by
  have closes (n : Nat) (g : CNF Nat) (budget : g.distinctVars.length ≤ n) :
      pick (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : pick g with
      | none => exact h
      | some w => have less := pick_decreases h; omega
    | succ n ih =>
      cases h : pick g with
      | none =>
        have stays : step g = g := by simp [step,h]
        simpa only [Function.iterate_fixed stays] using h
      | some w =>
        have smaller := pick_decreases h
        rw [Function.iterate_succ_apply]
        exact ih (step g) (by omega)
  exact closes _ _ le_rfl

end CanonicalResidual.LiteralSelector.NAEMotif
