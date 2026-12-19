import AutarkyProbeMemo
import AutarkyMemoLower

/-! The earlier connected family collapses under batch probing. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Finset

private theorem connected_fixed_empty (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (connectedFamily n) allowed).1 = allowed)
    (below : allowed ⊆ allMarks (connectedFamily n)) : allowed = ∅ := by
  let f := connectedFamily n
  have noHub {v : Nat} (hub : v = 2 * n ∨ v = 2 * n + 1) (s : Bool) : rail (v, s) ∉ allowed := by
    have occurs := (connectedFamily_var_iff n v).mpr (by omega)
    exact fixed_excludes f allowed stable occurs s (hub_probe n allowed hub s)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (below hp)
  have bounded := (connectedFamily_var_iff n v).mp occurs
  by_cases source : v < 2 * n
  · have excluded := source_probe_after_hubs n allowed (noHub (v := 2 * n) (Or.inl rfl) true)
      (noHub (v := 2 * n + 1) (Or.inr rfl) true) (v := v) source s
    exact fixed_excludes f allowed stable occurs s excluded hp
  · exact noHub (by omega) s hp

theorem connected_prepare_empty (n : Nat) :
    prepare (connectedFamily n) (allMarks (connectedFamily n)) = ∅ :=
  connected_fixed_empty n _ (prepare_fixed _ _) (prepare_subset _ _)

theorem connected_probe_trace (n fuel : Nat) :
    callTrace (probeMemoStep (connectedFamily n)) (fuel + 1) []
      [prepare (connectedFamily n) (allMarks (connectedFamily n))] = [∅] := by
  let f := connectedFamily n
  have prep : prepare f ∅ = ∅ :=
    Finset.Subset.antisymm (prepare_subset f ∅) (Finset.empty_subset _)
  have closed : close f ∅ = ∅ :=
    Finset.Subset.antisymm (close_subset f ∅) (Finset.empty_subset _)
  have step : probeMemoStep f ∅ = .answer false := by
    rw [probeMemoStep_eq, prep]
    simp [memoStep, closed]
  rw [connected_prepare_empty]
  change callTrace (probeMemoStep f) (fuel + 1) [] [∅] = [∅]
  cases fuel <;> simp [callTrace, runLogged, step]

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.connected_prepare_empty
#print axioms AutarkyConflictSearch.connected_probe_trace
