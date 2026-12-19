import ResidualTernaryTablePivot
import ResidualTerminalRescue

/-! Replay the uniform projector on the earlier fixed point, without supplying a summary. -/
namespace CanonicalResidual.TerminalWitness

open Cslib.Logic.PL

private abbrev pair : PairProjection.Input := (fixture,rescuedPair)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem synthesized_count :
    (TernaryTable.checked 6 (JointPivot.pool pair)).map List.length = some 4 := by
  decide +kernel

theorem bounded_table_rescues_fixture :
    ∃ g, TernaryTable.checked 6 (JointPivot.pool pair) = some g ∧ g.length = 4 ∧
      TernaryTablePivot.project 6 pair = some (PairProjection.outsideRows pair ++ g) ∧
      (PairProjection.outsideRows pair ++ g).length = 16 ∧
      (∀ h : CNF Nat, (∀ a, h.eval a = true ↔ ∃ f ∈ JointPivot.pool pair, f.eval a = true) →
        g.length ≤ h.length) := by
  cases h : TernaryTable.checked 6 (JointPivot.pool pair) with
  | none =>
    have count := synthesized_count
    simp [h] at count
  | some g =>
    have len : g.length = 4 := by simpa only [h,Option.map_some,Option.some.injEq] using synthesized_count
    have localBudget : (PairProjection.localRows pair).length = 16 := by decide
    have outsideCount : (PairProjection.outsideRows pair).length = 12 := by decide
    have fits : g.length ≤ (PairProjection.localRows pair).length := by omega
    refine ⟨g,rfl,len,by simp [TernaryTablePivot.project,h,fits],by simp [len,outsideCount],?_⟩
    intro candidate models
    simpa only [len] using compactSummary_minimal candidate models

/-- The pair scan detects progress even though the previous complete sweep stopped here. -/
theorem bounded_table_advances_terminal :
    ImplicationIntersection.Sweep.prepare fixture = fixture ∧
      (TernaryTablePivot.next 6 fixture).vars.toFinset.card + 2 ≤ fixture.vars.toFinset.card := by
  obtain ⟨g,_,_,works,_,_⟩ := bounded_table_rescues_fixture
  obtain ⟨e,he⟩ := TernaryTablePivot.pickPair_progress
    (e := rescuedPair) (by decide) (by decide) (by decide) works
  exact ⟨unchanged,TernaryTablePivot.next_decreases he⟩

end CanonicalResidual.TerminalWitness

#print axioms CanonicalResidual.TerminalWitness.bounded_table_rescues_fixture
#print axioms CanonicalResidual.TerminalWitness.bounded_table_advances_terminal
