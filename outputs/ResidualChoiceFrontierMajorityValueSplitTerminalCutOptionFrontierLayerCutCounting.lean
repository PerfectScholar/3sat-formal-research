import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCut

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut

set_option maxHeartbeats 1000000

theorem source_stays (q : Query) (i : Nat) : q.2.1 ∈ ball q i :=
  ball_nested q (Nat.zero_le i) (by simp [ball])

theorem passes_exact {q : Query} {i : Nat} :
    passes q (ball q i) = true ↔
      q.2.2 ∉ ball q i ∧ ∀ r ∈ q.1, rowCheck (ball q i) r = true := by
  simp [passes,List.all_eq_true,source_stays q i]

theorem blocked_radii_bound (q : Query) {d : Nat}
    (blocked : ∀ i < d, ∃ r ∈ q.1, rowCheck (ball q i) r = false) : d ≤ q.1.length := by
  classical
  choose pick listed fails using blocked
  let chooseRow (i : Nat) := if within : i < d then pick i within else (0,0,0)
  have used (i : Nat) (hi : i < d) : chooseRow i ∈ q.1 := by
    unfold chooseRow
    rw [dite_eq_left hi]
    exact listed i hi
  have rejected (i : Nat) (hi : i < d) : rowCheck (ball q i) (chooseRow i) = false := by
    unfold chooseRow
    rw [dite_eq_left hi]
    exact fails i hi
  have distinct {i j : Nat} (hi : i < d) (hj : j < d) (small : i < j) :
      chooseRow i ≠ chooseRow j := by
    intro same
    have pass := row_blocks_once (used i hi) small (rejected i hi)
    rw [same,rejected j hj] at pass
    contradiction
  have injection : Set.InjOn chooseRow (↑(Finset.range d) : Set Nat) := by
    intro i hi j hj same
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with less | eq | more
    · exact (distinct hi' hj' less same).elim
    · exact eq
    · exact (distinct hj' hi' more same.symm).elim
  have size := Finset.card_le_card_of_injOn chooseRow
    (s := Finset.range d) (t := q.1.toFinset)
    (fun i hi => List.mem_toFinset.mpr (used i (Finset.mem_range.mp hi))) injection
  simpa only [Finset.card_range] using size.trans (List.toFinset_card_le q.1)

theorem finds_if_more_layers_than_rows (q : Query) {d : Nat}
    (many : q.1.length < d) (scanned : d ≤ (frame q).2.1.length+1)
    (lowOutside : ∀ i < d, q.2.2 ∉ ball q i) : finds q = true := by
  by_contra noAnswer
  have blocked (i : Nat) (within : i < d) : ∃ r ∈ q.1, rowCheck (ball q i) r = false := by
    by_contra noRow
    have rows (r) (hr : r ∈ q.1) : rowCheck (ball q i) r = true := by
      cases verdict : rowCheck (ball q i) r
      · exact (noRow ⟨r,hr,verdict⟩).elim
      · rfl
    have pass := passes_exact.mpr ⟨lowOutside i within,rows⟩
    exact noAnswer ((finds_exact q).mpr ⟨i,by omega,pass⟩)
  exact (Nat.not_le_of_lt many) (blocked_radii_bound q blocked)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut
