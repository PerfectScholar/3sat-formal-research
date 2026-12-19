import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedEqualQuotientNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasisOrderGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient.Fixture

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BoardBasis.OrderEffect (groupedState alternatingState raw grouped_exact alternating_exact uniform)
open BoardBasis.OrderEffect (grouped alternating ordered before allArcs_uniform)
open SignedSharing (Source)

set_option maxHeartbeats 750000
attribute [local irreducible] reduce GuardImplicationTable.build

private theorem raw_cleanup {s : State} (rawForm : s.2 = raw)
    (zero : ∀ x ∈ List.range 6, representative s x = 0) : (reduce s).2 = [] := by
  have r0 : representative s 0 = 0 := zero 0 (by decide)
  have r1 : representative s 1 = 0 := zero 1 (by decide)
  have r2 : representative s 2 = 0 := zero 2 (by decide)
  have r3 : representative s 3 = 0 := zero 3 (by decide)
  have r4 : representative s 4 = 0 := zero 4 (by decide)
  have r5 : representative s 5 = 0 := zero 5 (by decide)
  unfold reduce relabel
  change Ports.Closure.cleaned (s.2.map (Pivot.rename (representative s))) = []
  rw [rawForm]
  change Ports.Closure.cleaned ([(0,1,2),(3,4,5)].map (Pivot.rename (representative s))) = []
  simp [List.map_cons,Pivot.rename,Ports.Closure.cleaned,Ports.Closure.tautology,r0,r1,r2,r3,r4,r5]

private theorem zero_representatives {s : State} (width : Width s)
    (occurs : ∀ x ∈ List.range 6, x ∈ Projected.keys s)
    (model : ∀ a, s.1.eval a = true → uniform a) :
    ∀ x ∈ List.range 6, representative s x = 0 := by
  intro x included
  exact Nat.le_zero.mp ((representative_spec width (occurs x included)).2.2 0
    (occurs 0 (by decide)) (fun a valid => model a valid x included))

private theorem grouped_width : Width groupedState := by
  change ∀ r ∈ BoardBasis.OrderEffect.grouped,r.length ≤ 2
  decide +kernel

private theorem alternating_width : Width alternatingState := by
  change ∀ r ∈ BoardBasis.OrderEffect.alternating,r.length ≤ 2
  decide +kernel

theorem grouped_no_raw : (reduce groupedState).2 = [] := by
  apply raw_cleanup rfl
  exact zero_representatives grouped_width (by decide +kernel) (fun a => (grouped_exact a).mp)

theorem alternating_no_raw : (reduce alternatingState).2 = [] := by
  apply raw_cleanup rfl
  exact zero_representatives alternating_width (by decide +kernel) (fun a => (alternating_exact a).mp)

private theorem answer_true {s : State} (width : Width s) (live : Sat s) (empty : s.2 = []) :
    MixedRegion.answer s = some true := by
  obtain ⟨a,model,_⟩ := live
  have exactSolve : TwoSAT.solve s.1 = true ↔ s.1.Satisfiable := by
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact and_iff_right width
  have pass := exactSolve.mpr ⟨a,model⟩
  simp [MixedRegion.answer,pass,empty]

private theorem uniform_board : uniform (fun _ => false) := by
  intro x _
  rfl

private theorem all_false_rows (f : SignedSharing.Form) : Source f (fun _ => false) :=
  fun _ _ => Or.inl rfl

theorem both_orders_decided :
    MixedRegion.answer (reduce groupedState) = some true ∧
      MixedRegion.answer (reduce alternatingState) = some true := by
  have satGrouped : Sat groupedState := ⟨_,(grouped_exact _).mpr uniform_board,all_false_rows raw⟩
  have satAlternating : Sat alternatingState := ⟨_,(alternating_exact _).mpr uniform_board,all_false_rows raw⟩
  exact ⟨answer_true (reduce_width grouped_width) ((reduce_sat grouped_width).mpr satGrouped) grouped_no_raw,
    answer_true (reduce_width alternating_width) ((reduce_sat alternating_width).mpr satAlternating) alternating_no_raw⟩

private theorem ordered_exact {c : CNF Nat}
    (cycle : ∀ a, c.eval a = true ↔ uniform a) (a : Nat → Bool) :
    (ordered c).eval a = true ↔ uniform a := by
  rw [ordered,CNF.eval_append,Bool.and_eq_true_iff,cycle]
  exact ⟨And.right,fun h => ⟨(CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp (allArcs_uniform a h) r (List.mem_filter.mp used).1,h⟩⟩

private theorem ordered_decided {c : CNF Nat}
    (inputWidth : Width (ordered c,raw))
    (occurs : ∀ x ∈ List.range 6, x ∈ Projected.keys (ordered c,raw))
    (cycle : ∀ a, c.eval a = true ↔ uniform a) :
    MixedRegion.answer (reduce (ordered c,raw)) = some true := by
  have exactness := ordered_exact cycle
  have live : Sat (ordered c,raw) :=
    ⟨_,(exactness _).mpr uniform_board,all_false_rows raw⟩
  have empty := raw_cleanup (s := (ordered c,raw)) rfl
    (zero_representatives inputWidth occurs (fun a => (exactness a).mp))
  exact answer_true (reduce_width inputWidth) ((reduce_sat inputWidth).mpr live) empty

theorem both_inputs_decided_before_basis :
    MixedRegion.answer (reduce (ordered grouped,raw)) = some true ∧
      MixedRegion.answer (reduce (ordered alternating,raw)) = some true := by
  exact ⟨ordered_decided
      (by change ∀ r ∈ ordered grouped,r.length ≤ 2; decide +kernel) (by decide +kernel) grouped_exact,
    ordered_decided
      (by change ∀ r ∈ ordered alternating,r.length ≤ 2; decide +kernel) (by decide +kernel) alternating_exact⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient.Fixture
