import ResidualBoundedPivot

/-! Saturation computes the exact relation on every surviving variable. -/
namespace CanonicalResidual.BoundedPivot

open Cslib.Logic.PL

theorem output_pivot_absent (p : Input) : p.2 ∉ (output p).vars := by
  intro used
  obtain ⟨r, hr, sign, lit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | added
  · exact outside_notMem p (CNF.mem_vars.mpr ⟨r,old,sign,lit⟩)
  · obtain ⟨raw, listed, rfl⟩ := List.mem_map.mp added
    obtain ⟨left, hleft, tail⟩ := List.mem_flatMap.mp listed
    obtain ⟨right, hright, rfl⟩ := List.mem_map.mp tail
    rcases List.mem_append.mp (List.mem_dedup.mp lit) with hl | hr
    · exact CNF.notMem_vars_restrict (localRows p) p.2 false
        (CNF.mem_vars.mpr ⟨left,hleft,sign,hl⟩)
    · exact CNF.notMem_vars_restrict (localRows p) p.2 true
        (CNF.mem_vars.mpr ⟨right,hright,sign,hr⟩)

theorem reduce_vars (f : CNF Nat) : (reduce f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r, hr, b, hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨c, hc, here⟩ := List.mem_flatten.mp
    (reduce_literals f (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact CNF.mem_vars.mpr ⟨c,hc,b,here⟩

theorem reduce_exact (f : CNF Nat) (a : Nat → Bool) :
    (reduce f).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v ∈ (reduce f).vars, b v = a v) ∧ f.eval b = true := by
  cases found : pick f with
  | none =>
    rw [show reduce f = f by simp [reduce,found]]
    constructor
    · exact fun good => ⟨a,fun _ _ => rfl,good⟩
    · rintro ⟨b,agrees,good⟩
      exact (CNF.eval_congr (fun v hv => (agrees v hv).symm)).trans good
  | some pivot =>
    rw [show reduce f = output (f,pivot) by simp [reduce,found]]
    constructor
    · intro good
      obtain ⟨val,orig⟩ := (output_exact (f,pivot) a).mp good
      refine ⟨Function.update a pivot val, fun v hv => ?_, orig⟩
      have absent := output_pivot_absent (f,pivot)
      have apart : v ≠ pivot := fun eq => absent (eq ▸ hv)
      exact Function.update_of_ne apart val a
    · rintro ⟨b,agrees,good⟩
      have atModel : (output (f,pivot)).eval b = true := by
        refine (output_exact (f,pivot) b).mpr ⟨b pivot,?_⟩
        rwa [Function.update_eq_self]
      exact (CNF.eval_congr (fun v hv => (agrees v hv).symm)).trans atModel

private theorem iterate_exact (n : Nat) (s : Stage) (ok : finishedSound s) :
    let g := (advance^[n] s).2
    g.vars ⊆ s.2.vars ∧
      ∀ a : Nat → Bool, g.eval a = true ↔ ∃ b : Nat → Bool,
        (∀ v ∈ g.vars, b v = a v) ∧ s.2.eval b = true := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ h => h, fun a => ⟨fun good => ⟨a,fun _ _ => rfl,good⟩,?_⟩⟩
    rintro ⟨b,same,good⟩
    exact (CNF.eval_congr (fun v hv => (same v hv).symm)).trans good
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨sub,exactLater⟩ := ih (advance s) (advance_sound ok)
    have stageExact (a : Nat → Bool) : (advance s).2.eval a = true ↔ ∃ b : Nat → Bool,
        (∀ v ∈ (advance s).2.vars, b v = a v) ∧ s.2.eval b = true := by
      rw [advance_formula ok]
      exact reduce_exact s.2 a
    have stageVars : (advance s).2.vars ⊆ s.2.vars := by
      rw [advance_formula ok]
      exact reduce_vars s.2
    refine ⟨fun _ hv => stageVars (sub hv),fun a => ⟨?_,?_⟩⟩
    · intro reached
      obtain ⟨b,keep,step⟩ := (exactLater a).mp reached
      obtain ⟨c,keepStep,orig⟩ := (stageExact b).mp step
      exact ⟨c,fun v hv => (keepStep v (sub hv)).trans (keep v hv),orig⟩
    · rintro ⟨b,keep,good⟩
      exact (exactLater a).mpr ⟨b,keep,(stageExact b).mpr ⟨b,fun _ _ => rfl,good⟩⟩

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v ∈ (prepare f).vars, b v = a v) ∧ f.eval b = true :=
  (iterate_exact (f.length+1) (false,f) (by simp [finishedSound])).2 a

end CanonicalResidual.BoundedPivot

#print axioms CanonicalResidual.BoundedPivot.output_pivot_absent
#print axioms CanonicalResidual.BoundedPivot.prepare_exact
