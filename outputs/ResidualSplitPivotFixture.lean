import ResidualTwoTerminalActivatedBody
import ResidualBoundedPivotNative

/-! A kernel-checked counterexample to coverage by the width-three pivot schedule. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL TransparentSingleton

private def complementaryPair (r : Clause Nat) : Bool := r.any fun l => r.contains (l.1,!l.2)

private theorem nonTaut_falsifies {r : Clause Nat} (no : complementaryPair r = false) :
    ∃ a : Nat → Bool, r.eval a = false := by
  let a (v : Nat) := r.contains (v,false)
  refine ⟨a,Bool.eq_false_iff.mpr ?_⟩
  intro good
  obtain ⟨⟨v,b⟩,shown,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
  cases b
  · simp [a] at yes
    exact yes shown
  · have opposite : (v,false) ∈ r := by
      apply List.contains_iff_mem.mp
      simpa [Literal.eval,a] using yes
    have taut : complementaryPair r = true := by
      refine List.any_eq_true.mpr ⟨(v,true),shown,?_⟩
      exact List.contains_iff_mem.mpr opposite
    rw [taut] at no
    contradiction

theorem residual_no_extra_deletion (f : CNF Nat)
    (no : ∀ r ∈ withoutSpokes (PhaseHardness.compile f) false true, complementaryPair r = false) :
    residual f = withoutSpokes (PhaseHardness.compile f) false true := by
  rw [residual_rows]
  apply List.filter_eq_self.mpr
  intro r present
  obtain ⟨a,falseOn⟩ := nonTaut_falsifies (no r present)
  have kept : r ∈ prune (phaseRows (PhaseHardness.compile f) false true) := by
    by_contra gone
    have yes := deleted_base_row_true present gone a
    simp [falseOn] at yes
  rw [prune_phase_eq,← compiledPhase_rows] at kept
  exact (List.mem_filter.mp kept).2

private def counterexample : CNF Nat :=
  [[(0,true),(3,true),(1,true)],[(1,false),(3,true),(0,true)],
   [(1,true),(0,false),(3,false)],[(3,false),(2,false),(1,true)],
   [(1,true),(0,false),(3,true)]]

private def counterexampleReveal : CNF Nat :=
  [[(16,true),(14,true)],[(14,false),(28,true),(20,true)],[(20,false),(22,true)],
   [(22,false),(28,true),(16,true)],[(20,true),(38,true)],[(38,false),(16,false),(28,false)],
   [(28,false),(62,true)],[(62,false),(24,false),(20,true)],
   [(20,true),(94,true)],[(94,false),(16,false),(28,true)]]

private theorem counterexample_reveal : reveal counterexample = counterexampleReveal := by
  have noExtra : residual counterexample = withoutSpokes (PhaseHardness.compile counterexample) false true := by
    apply residual_no_extra_deletion
    intro r hr
    have calcTrue : (withoutSpokes (PhaseHardness.compile counterexample) false true).all
        (fun row => !complementaryPair row) = true := by decide
    exact Bool.eq_false_iff.mpr (fun yes => by
      have no := List.all_eq_true.mp calcTrue r hr
      simp [yes] at no)
  rw [reveal,Function.comp_apply,noExtra]
  decide

theorem greedy_retains_a_split :
    ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧
      BoundedPivot.admissible (reveal f,sourceName (splitName 1)) = true ∧
      sourceName (splitName 1) ∈ (BoundedPivot.prepare (reveal f)).vars ∧
      BoundedPivot.pick (BoundedPivot.prepare (reveal f)) = none := by
  refine ⟨counterexample,by decide,?_⟩
  rw [counterexample_reveal]
  refine ⟨by decide,by decide,BoundedPivot.prepare_fixed _⟩

theorem greedy_obstruction_is_width :
    let p : BoundedPivot.Input := (BoundedPivot.prepare (reveal counterexample),sourceName (splitName 1))
    (BoundedPivot.phase p false).length = 3 ∧ (BoundedPivot.phase p true).length = 1 ∧
      (BoundedPivot.localRows p).length = 4 ∧
      (BoundedPivot.summary p).any (fun r => decide (3 < r.length)) = true := by
  rw [counterexample_reveal]
  decide

theorem reversing_clauses_removes_every_split (i : Nat) (inRange : i < counterexample.length) :
    sourceName (splitName i) ∉ (BoundedPivot.prepare (reveal counterexample).reverse).vars := by
  rw [counterexample_reveal]
  have tested : (List.range counterexample.length).all (fun j =>
      !(BoundedPivot.prepare counterexampleReveal.reverse).vars.contains (sourceName (splitName j))) = true := by
    decide
  have pass := List.all_eq_true.mp tested i (List.mem_range.mpr inRange)
  simpa using pass

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.greedy_retains_a_split
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.greedy_obstruction_is_width
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reversing_clauses_removes_every_split
