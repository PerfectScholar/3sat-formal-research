import ResidualTernaryGuardQuotientParity
import ResidualTernaryGuardAffineBinaryBarrier

/-! Characterize when the previous binary exchange sees no new information. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

def TwoNameCompletion (s : State) (es : Equations) : Prop :=
  ∀ x y (a : Assignment), s.1.eval a = true →
    ∃ t, s.1.eval t = true ∧ es.Holds t ∧ t x = a x ∧ t y = a y

theorem old_step_preserves_frame {s : State} {es : Equations} {R : Nat → Bool → Assignment → Prop}
    (patch : RelativePatch s R) (valid : CheckedInput s) (full : TwoNameCompletion s es)
    {g : Form} (before : ∀ a : Assignment, s.1.eval a = true → g.eval a = true) (a : Assignment)
    (base : s.1.eval a = true) : (AffineExchange.step (AffineExchange.plan s es) g).eval a = true := by
  let h := Learning.cycle (Learning.plan s) g
  let E := extend (guards s) es h
  have inside : h.Sublist (Learning.plan s).1.1 := List.filter_sublist
  have short : Binary h := fun r hr => ((BinaryCoreSummary.catalog_spec _ _).mp (inside.subset hr)).1
  have live (t : Assignment) := binary_cycle_preserves_frame patch valid before t
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have width := ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hr).1).1
  have why : h.contains r = true ∨ affineImplies E r = true := Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2
  rcases why with old | added
  · exact (CNF.eval_eq_true_iff ..).mp (live a base) r (List.contains_iff_mem.mp old)
  · obtain ⟨x,y,scope⟩ := Feedback.Pairwise.test_names r width
    obtain ⟨t,binary,affine,hx,hy⟩ := full x y a base
    have extends' : E.Holds t := (extend_exact short (live t binary)).mpr affine
    have same : r.eval t = r.eval a :=
      Clause.eval_congr fun l hl => (scope l hl).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)
    exact same ▸ (affineImplies_exact E r).mp added t extends'

theorem old_rounds_preserve_frame {s : State} {es : Equations} {R : Nat → Bool → Assignment → Prop}
    (patch : RelativePatch s R) (valid : CheckedInput s) (full : TwoNameCompletion s es)
    (n : Nat) (a : Assignment) (base : s.1.eval a = true) :
    (AffineExchange.rounds s es n).eval a = true := by
  induction n generalizing a with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp base r (List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
  | succ n ih =>
    change (((AffineExchange.step (AffineExchange.plan s es))^[n+1] (Learning.initial s))).eval a = true
    rw [Function.iterate_succ_apply']
    exact old_step_preserves_frame patch valid full ih a base

private theorem packed_preserves_frame {s : State} {es : Equations} {R : Nat → Bool → Assignment → Prop}
    (patch : RelativePatch s R) (valid : CheckedInput s) (full : TwoNameCompletion s es)
    (a : Assignment) (base : s.1.eval a = true) :
    ((AffineExchange.close s es,s.2) : State).1.eval a = true := by
  change (AffineExchange.rounds s es (Learning.plan s).1.1.length).eval a = true
  exact old_rounds_preserve_frame patch valid full _ a base

theorem old_state_preserves_frame {f : Form} {R : Nat → Bool → Assignment → Prop}
    (patch : RelativePatch (prepare f) R) (full : TwoNameCompletion (prepare f) (sourceEquations f))
    (a : Assignment) (base : (prepare f).1.eval a = true) :
    (AffineExchange.state f).1.eval a = true := by
  unfold AffineExchange.state
  exact packed_preserves_frame patch (show CheckedInput (prepare f) from load_checked _) full a base

private theorem packed_guards_within (s : State) (es : Equations) :
    guards (AffineExchange.close s es,s.2) ⊆ guards s := by
  intro v candidate
  rcases List.mem_append.mp (List.mem_dedup.mp candidate) with fromFrame | fromGroup
  · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp fromFrame)
    have sub : (AffineExchange.close s es).Sublist (Learning.plan s).1.1 :=
      AffineExchange.rounds_bounded s es (Learning.plan s).1.1.length
    exact ((BinaryCoreSummary.catalog_spec _ r).mp (sub.subset hr)).2 (v,b) lit
  · exact List.mem_dedup.mpr (List.mem_append_right _ fromGroup)

theorem old_guards_within (f : Form) : guards (AffineExchange.state f) ⊆ guards (prepare f) :=
  packed_guards_within (prepare f) (sourceEquations f)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity
