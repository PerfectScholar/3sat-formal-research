import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRace

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

set_option maxHeartbeats 1300000

private theorem grow_congr (f : Frame) {a b : List Nat} (same : a.toFinset = b.toFinset) :
    grow f a = grow f b := by
  have agree (v : Nat) : a.contains v = b.contains v := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact (List.mem_toFinset.symm.trans (same ▸ List.mem_toFinset))
  unfold grow
  apply congrArg (fun p => f.2.1.filter p)
  funext v
  have sides : adjacent a v = adjacent b v := by
    funext e
    simp only [adjacent,agree]
  simp only [agree,sides]

private theorem next_wave (q : Query) (root i : Nat) :
    wave q root (i+1) = grow (frame q) (wave q root i) := by
  rw [wave,Function.iterate_succ_apply']
  rfl

theorem wave_flat_before_key_count {q : Query} {root : Nat} (named : root ∈ (frame q).2.1) :
    ∃ i < (frame q).2.1.length, (wave q root i).toFinset = (wave q root (i+1)).toFinset := by
  by_contra failure
  push Not at failure
  have strict {i : Nat} (earlier : i < (frame q).2.1.length) :
      (wave q root i).toFinset.card < (wave q root (i+1)).toFinset.card := by
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,failure i earlier⟩)
    intro v used
    exact List.mem_toFinset.mpr (wave_nested named (Nat.le_succ i) (List.mem_toFinset.mp used))
  have growth (i : Nat) (bound : i ≤ (frame q).2.1.length) :
      i+1 ≤ (wave q root i).toFinset.card := by
    induction i with
    | zero => simp [wave]
    | succ i ih =>
      have next := strict (Nat.lt_of_succ_le bound)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le bound)).trans_lt next)
  have within (i : Nat) : (wave q root i).toFinset ⊆ (frame q).2.1.toFinset := by
    intro v used
    exact List.mem_toFinset.mpr (wave_scoped named i (List.mem_toFinset.mp used))
  have excess := growth _ le_rfl
  have upper := (Finset.card_le_card (within (frame q).2.1.length)).trans (List.toFinset_card_le _)
  omega

private theorem wave_stable_from {q : Query} {root i : Nat}
    (flat : (wave q root i).toFinset = (wave q root (i+1)).toFinset) (k : Nat) :
    (wave q root (i+k)).toFinset = (wave q root i).toFinset := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (wave q root (i+k+1)).toFinset = _
    rw [next_wave,grow_congr _ ih,← next_wave,← flat]

theorem wave_stable_at_key_count {q : Query} {root : Nat} (named : root ∈ (frame q).2.1)
    {j : Nat} (later : (frame q).2.1.length ≤ j) :
    (wave q root j).toFinset = (wave q root (frame q).2.1.length).toFinset := by
  obtain ⟨i,early,flat⟩ := wave_flat_before_key_count named
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (early.le.trans later)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le early.le
  calc
    (wave q root j).toFinset = (wave q root i).toFinset := by rw [ha]; exact wave_stable_from flat a
    _ = (wave q root (frame q).2.1.length).toFinset := by rw [hb]; exact (wave_stable_from flat b).symm

theorem same_profile_finite (q : Query) (u v : Nat) :
    SameProfile q u v ↔
      ∀ i ≤ (frame q).2.1.length,
        (u ∈ wave q q.2.1 i ↔ v ∈ wave q q.2.1 i) ∧
          (u ∈ wave q q.2.2 i ↔ v ∈ wave q q.2.2 i) := by
  refine ⟨fun h i _ => h i,?_⟩
  intro h i
  by_cases within : i ≤ (frame q).2.1.length
  · exact h i within
  · have high : q.2.1 ∈ (frame q).2.1 := by simp [frame,Ports.Closure.keys]
    have low : q.2.2 ∈ (frame q).2.1 := by simp [frame,Ports.Closure.keys]
    have highLater := wave_stable_at_key_count high (Nat.le_of_lt (Nat.lt_of_not_ge within))
    have lowLater := wave_stable_at_key_count low (Nat.le_of_lt (Nat.lt_of_not_ge within))
    simp only [← List.mem_toFinset,highLater,lowLater]
    simpa only [List.mem_toFinset] using h (frame q).2.1.length le_rfl

theorem final_wins_exact (q : Query) (v : Nat) :
    v ∈ (run q (frame q).2.1.length).2.2 ↔
      ∃ i, v ∈ wave q q.2.1 i ∧ ∀ j < i, v ∉ wave q q.2.2 j := by
  rw [wins_exact]
  refine ⟨fun ⟨i,_,seen,earliest⟩ => ⟨i,seen,earliest⟩,?_⟩
  rintro ⟨i,seen,earliest⟩
  by_cases inTime : i ≤ (frame q).2.1.length
  · exact ⟨i,inTime,seen,earliest⟩
  · have high : q.2.1 ∈ (frame q).2.1 := by simp [frame,Ports.Closure.keys]
    have later : (frame q).2.1.length < i := Nat.lt_of_not_ge inTime
    have stable := wave_stable_at_key_count high later.le
    have atFuel : v ∈ wave q q.2.1 (frame q).2.1.length := by
      apply List.mem_toFinset.mp
      rw [← stable]
      exact List.mem_toFinset.mpr seen
    exact ⟨_,le_rfl,atFuel,fun j hj => earliest j (hj.trans later)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
