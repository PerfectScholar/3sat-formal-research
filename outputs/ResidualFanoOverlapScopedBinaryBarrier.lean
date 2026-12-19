import ResidualFanoOverlapScopedBinary

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary

open Cslib.Logic.PL
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
open GuardedCoreProjection (Projects modelTable)
open BoundaryStates (MajorityClosed majority)
open SemanticJointPivot (Binary)

set_option maxHeartbeats 1550000

private def markers (ns : List Nat) : CNF Nat := ns.map fun v => [(v,false),(v,true)]

private theorem markers_true (ns : List Nat) (a : Nat → Bool) : (markers ns).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r found
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp found
  cases h : a v <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

/-- This reference formula is used only to transfer the majority characterization. -/
private def reference (q : Boundary.Query) : CNF Nat :=
  q.1.1 ++ PairProjection.disjoin q.1.2.1 q.1.2.2 ++ markers q.2

private theorem reference_scope (q : Boundary.Query) : q.2 ⊆ (reference q).vars := by
  intro v used
  have lit : (v,false) ∈ ([(v,false),(v,true)] : Clause Nat) := List.mem_cons_self
  have row : [(v,false),(v,true)] ∈ reference q :=
    List.mem_append_right _ (List.mem_map_of_mem used)
  exact CNF.mem_vars.mpr ⟨_,row,false,lit⟩

private theorem reference_eval (q : Boundary.Query) (a : Nat → Bool) :
    (reference q).eval a = true ↔ q.1.1.eval a = true ∧ Model q.1.2 a := by
  simp only [reference,CNF.eval_append,Bool.and_eq_true,markers_true,and_true,PairProjection.disjoin_eval,Model]

private theorem reference_projects (q : Boundary.Query) (a : Nat → Bool) :
    Projects (reference q) q.2 a ↔ Boundary.Wide.Projection q a := by
  constructor
  · rintro ⟨t,held,agree⟩
    obtain ⟨base,phases⟩ := (reference_eval q t).mp held
    exact ⟨t,base,phases,agree⟩
  · rintro ⟨t,base,phases,agree⟩
    exact ⟨t,(reference_eval q t).mpr ⟨base,phases⟩,agree⟩

theorem projection_agrees (q : Boundary.Query) {a b : Nat → Bool}
    (same : ∀ v ∈ q.2,a v = b v) : Boundary.Wide.Projection q a ↔ Boundary.Wide.Projection q b := by
  constructor
  · rintro ⟨t,base,phases,compare⟩
    exact ⟨t,base,phases,fun v hv => (compare v hv).trans (same v hv)⟩
  · rintro ⟨t,base,phases,compare⟩
    exact ⟨t,base,phases,fun v hv => (compare v hv).trans (same v hv).symm⟩

theorem inspect_iff_majority {q : CNF Nat × Located} (width : Binary q.1) :
    (inspect q).isSome = true ↔ MajorityClosed (Boundary.Wide.Projection (query q)) := by
  constructor
  · intro accepted
    obtain ⟨g,binary,exact'⟩ := (inspect_iff_binary width).mp accepted
    intro a b c pa pb pc
    exact (exact' _).mp (BinaryCoreSummary.widthTwo_majority g binary a b c
      ((exact' a).mpr pa) ((exact' b).mpr pb) ((exact' c).mpr pc))
  · intro closed
    let v := query q
    let f := reference v
    let g := BinaryCoreSummary.summary (modelTable f) v.2
    have inherited : MajorityClosed (Projects f v.2) := by
      intro a b c pa pb pc
      exact (reference_projects v _).mpr (closed a b c
        ((reference_projects v a).mp pa) ((reference_projects v b).mp pb)
        ((reference_projects v c).mp pc))
    have check := BinaryCoreSummary.exact_if_majority f v.2 (reference_scope v) inherited
    have exact' := (BinaryCoreSummary.exactCheck_iff f v.2 (reference_scope v)).mp check
    exact (inspect_iff_binary width).mpr
      ⟨g,BinaryCoreSummary.summary_width _ _,fun a => (exact' a).trans (reference_projects v a)⟩

theorem inspect_iff_auxiliary {q : CNF Nat × Located} (width : Binary q.1) :
    (inspect q).isSome = true ↔ ∃ g : CNF Nat, Binary g ∧
      ∀ a, Projects g (scope q.2) a ↔ Boundary.Wide.Projection (query q) a := by
  constructor
  · intro ok
    obtain ⟨g,binary,exact'⟩ := (inspect_iff_binary width).mp ok
    refine ⟨g,binary,fun a => ?_⟩
    constructor
    · rintro ⟨t,model,same⟩
      exact (projection_agrees (query q) same).mp ((exact' t).mp model)
    · intro model
      exact ⟨a,(exact' a).mpr model,fun _ _ => rfl⟩
  · rintro ⟨g,binary,exact'⟩
    apply (inspect_iff_majority width).mpr
    intro a b c pa pb pc
    exact (exact' _).mp (BinaryCoreSummary.projected_majority g (scope q.2) binary a b c
      ((exact' a).mpr pa) ((exact' b).mpr pb) ((exact' c).mpr pc))

theorem no_auxiliary_when_declined {q : CNF Nat × Located} (width : Binary q.1)
    (failed : inspect q = none) {g : CNF Nat} (binary : Binary g) :
    ¬ ∀ a, Projects g (scope q.2) a ↔ Boundary.Wide.Projection (query q) a := by
  intro exact'
  have found := (inspect_iff_auxiliary width).mpr ⟨g,binary,exact'⟩
  rw [failed] at found
  contradiction

theorem declined_majority_witness {q : CNF Nat × Located} (width : Binary q.1)
    (failed : inspect q = none) :
    ∃ a b c : Nat → Bool, Boundary.Wide.Projection (query q) a ∧
      Boundary.Wide.Projection (query q) b ∧ Boundary.Wide.Projection (query q) c ∧
      ¬ Boundary.Wide.Projection (query q) (fun v => majority (a v) (b v) (c v)) := by
  classical
  have no : ¬ MajorityClosed (Boundary.Wide.Projection (query q)) := by
    intro closure
    have yes := (inspect_iff_majority width).mpr closure
    rw [failed] at yes
    contradiction
  unfold MajorityClosed at no
  push Not at no
  exact no

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary
