import AutarkyHubCore
import AutarkyPreparedProjection

/-! Consistency-aware projection on the guarded buffered formulas. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

def guardLabel (n i : Nat) : Nat := n + 3 + i

private def guardBlock (n i : Nat) : CNF Nat :=
  [[(guardLabel n i, true), (n + 1, true), (n + 2, true)],
   [(guardLabel n i, false), (n + 1, true), (n + 2, true)],
   [(guardLabel n i, false), (i, true), (n + 1, true)],
   [(guardLabel n i, false), (i, false), (n + 2, true)]]

def guardedBuffered (n : Nat) : CNF Nat :=
  bufferedFamily n ++ (List.range n).flatMap (guardBlock n)

theorem guardedBuffered_append (n : Nat) :
    ∃ added : CNF Nat, guardedBuffered n = bufferedFamily n ++ added :=
  ⟨_, rfl⟩

private theorem anchor_row (n : Nat) : [(n, true)] ∈ guardedBuffered n :=
  List.mem_append_left _ (bufferedFamily_anchor_row n)

private theorem guard_bridge (n : Nat) {i : Nat} (within : i < n) (s : Bool) :
    [(guardLabel n i, s), (n + 1, true), (n + 2, true)] ∈ guardedBuffered n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr within, by cases s <;> simp [guardBlock]⟩)

theorem guardedBuffered_occurs (n v : Nat) : v ∈ (guardedBuffered n).vars ↔ v < 2 * n + 3 := by
  constructor
  · intro occurs
    obtain ⟨c, inFormula, s, lit⟩ := CNF.mem_vars.mp occurs
    rcases List.mem_append.mp inFormula with old | extension
    · have past : v ∈ (bufferedFamily n).vars := CNF.mem_vars.mpr ⟨c, old, s, lit⟩
      have bound := (bufferedFamily_occurs n v).mp past
      omega
    · obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp extension
      have bound := List.mem_range.mp hi
      simp only [guardBlock, List.mem_cons, List.not_mem_nil, or_false] at row
      rcases row with rfl | rfl | rfl | rfl <;> simp [guardLabel] at lit <;> omega
  · intro bound
    by_cases earlier : v < n + 3
    · obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp ((bufferedFamily_occurs n v).mpr earlier)
      exact CNF.mem_vars.mpr ⟨c, List.mem_append_left _ hc, s, lit⟩
    · have eq : guardLabel n (v - (n + 3)) = v := by unfold guardLabel; omega
      have row := guard_bridge n (i := v - (n + 3)) (by omega) true
      rw [eq] at row
      exact CNF.mem_vars.mpr ⟨_, row, true, by simp⟩

theorem guardedBuffered_core (n : Nat) : HubCore (guardedBuffered n) (n + 1) (n + 2) := by
  refine ⟨by omega, fun s t => List.mem_append_left _ (bufferedFamily_core_row n s t), ?_⟩
  intro v occurs left right s
  have bound := (guardedBuffered_occurs n v).mp occurs
  by_cases earlier : v ≤ n
  · exact List.mem_append_left _ (bufferedFamily_bridge_row n earlier s)
  · have eq : guardLabel n (v - (n + 3)) = v := by unfold guardLabel; omega
    have row := guard_bridge n (i := v - (n + 3)) (by omega) s
    simpa only [eq] using row

theorem guardedBuffered_size (n : Nat) : (guardedBuffered n).length = 7 * n + 7 := by
  have count (xs : List Nat) : (xs.flatMap (guardBlock n)).length = 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons v rest ih => simp [guardBlock, ih, Nat.mul_succ]
  simp only [guardedBuffered, List.length_append, bufferedFamily_size, count, List.length_range]
  omega

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

def extraGuardMarks (n : Nat) : Finset Nat :=
  (Finset.range n).biUnion fun i => {rail (guardLabel n i, true), rail (guardLabel n i, false)}

theorem mem_extraGuardMarks (n v : Nat) (s : Bool) :
    rail (v, s) ∈ extraGuardMarks n ↔ n + 3 ≤ v ∧ v < 2 * n + 3 := by
  simp only [extraGuardMarks, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, rail_eq]
  constructor
  · rintro ⟨i, hi, (⟨name, _⟩ | ⟨name, _⟩)⟩ <;> unfold guardLabel at name <;> omega
  · rintro ⟨lower, upper⟩
    have name : v = guardLabel n (v - (n + 3)) := by unfold guardLabel; omega
    refine ⟨v - (n + 3), by omega, ?_⟩
    cases s
    · exact Or.inr ⟨name, rfl⟩
    · exact Or.inl ⟨name, rfl⟩

def guardedPrefixMarks (n k : Nat) (bits : Nat → Bool) : Finset Nat :=
  bufferedPrefixMarks n k bits ∪ extraGuardMarks n

theorem mem_guardedPrefixMarks (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) (v : Nat) (s : Bool) :
    rail (v, s) ∈ guardedPrefixMarks n k bits ↔
      v < 2 * n + 3 ∧ (v = n → s = true) ∧ (v < k → s = bits v) := by
  simp only [guardedPrefixMarks, Finset.mem_union, mem_bufferedPrefixMarks, mem_extraGuardMarks]
  constructor
  · rintro (⟨bound, anchor, early⟩ | ⟨lower, upper⟩)
    · exact ⟨by omega, anchor, early⟩
    · exact ⟨upper, fun eq => (show False by omega).elim, fun hk => (show False by omega).elim⟩
  · rintro ⟨bound, anchor, early⟩
    by_cases below : v < n + 3
    · exact Or.inl ⟨below, anchor, early⟩
    · exact Or.inr ⟨by omega, bound⟩

theorem guardedPrefixMarks_subset (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    guardedPrefixMarks n k bits ⊆ allMarks (guardedBuffered n) := by
  intro p hp
  rcases Finset.mem_union.mp hp with old | guard
  · obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (bufferedPrefixMarks_subset n k bits old)
    have bound := (bufferedFamily_occurs n v).mp occurs
    exact mem_allMarks.mpr ⟨v, (guardedBuffered_occurs n v).mpr (by omega), s, rfl⟩
  · obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp guard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have bound := Finset.mem_range.mp hi
    have occurs := (guardedBuffered_occurs n (guardLabel n i)).mpr (by unfold guardLabel; omega)
    rcases hs with rfl | rfl
    · exact mem_allMarks.mpr ⟨_, occurs, true, rfl⟩
    · exact mem_allMarks.mpr ⟨_, occurs, false, rfl⟩

theorem guardedPrefixMarks_core (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) (s : Bool) :
    rail (n + 1, s) ∈ guardedPrefixMarks n k bits ∧ rail (n + 2, s) ∈ guardedPrefixMarks n k bits := by
  constructor <;> apply (mem_guardedPrefixMarks n k bits cap _ s).mpr <;>
    exact ⟨by omega, fun eq => (show False by omega).elim, fun early => (show False by omega).elim⟩

private theorem erase_hits (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n)
    (p : Nat) (notAnchor : p ≠ rail (n, true)) :
    ∀ c ∈ guardedBuffered n, ∃ l ∈ c, rail l ∈ (guardedPrefixMarks n k bits).erase p := by
  let marks := guardedPrefixMarks n k bits
  let after := marks.erase p
  have keep {q : Nat} (inMarks : q ∈ marks) (distinct : q ≠ p) : q ∈ after :=
    Finset.mem_erase.mpr ⟨distinct, inMarks⟩
  have anchor : rail (n, true) ∈ after :=
    keep ((mem_guardedPrefixMarks n k bits cap _ _).mpr
      ⟨by omega, fun _ => rfl, fun hv => (show False by omega).elim⟩) (Ne.symm notAnchor)
  have hubs : (∀ s : Bool, rail (n + 1, s) ∈ after) ∨ (∀ s : Bool, rail (n + 2, s) ∈ after) := by
    by_cases removedLeft : p = rail (n + 1, true) ∨ p = rail (n + 1, false)
    · refine Or.inr fun s => keep (guardedPrefixMarks_core n k bits cap s).2 ?_
      intro eq
      rcases removedLeft with h | h <;> rw [h] at eq <;> have diff := (rail_eq.mp eq).1 <;> omega
    · refine Or.inl fun s => keep (guardedPrefixMarks_core n k bits cap s).1 ?_
      intro eq
      cases s
      · exact removedLeft (Or.inr eq.symm)
      · exact removedLeft (Or.inl eq.symm)
  have bridge (v : Nat) (s : Bool) :
      ∃ l ∈ [(v, s), (n + 1, true), (n + 2, true)], rail l ∈ after := by
    rcases hubs with left | right
    · exact ⟨(n + 1, true), by simp, left true⟩
    · exact ⟨(n + 2, true), by simp, right true⟩
  have guarded (i : Nat) (hi : i < n) (s : Bool) (j : Nat) (isHub : j = n + 1 ∨ j = n + 2) :
      ∃ l ∈ [(guardLabel n i, false), (i, s), (j, true)], rail l ∈ after := by
    have hasGuard : rail (guardLabel n i, false) ∈ marks :=
      Finset.mem_union_right _ ((mem_extraGuardMarks n (guardLabel n i) false).mpr (by unfold guardLabel; omega))
    by_cases gone : rail (guardLabel n i, false) = p
    · have hasHub : rail (j, true) ∈ marks := by
        rcases isHub with rfl | rfl
        · exact (guardedPrefixMarks_core n k bits cap true).1
        · exact (guardedPrefixMarks_core n k bits cap true).2
      exact ⟨(j, true), by simp, keep hasHub (fun eq => by rw [← gone] at eq; simp [rail_eq] at eq)⟩
    · exact ⟨(guardLabel n i, false), by simp, keep hasGuard gone⟩
  intro c hc
  rcases List.mem_append.mp hc with base | added
  · exact bufferedFamily_rows_hit n after anchor hubs c base
  · obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp added
    have bound := List.mem_range.mp hi
    simp only [guardBlock, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl | rfl | rfl
    · exact bridge _ true
    · exact bridge _ false
    · exact guarded i bound true _ (Or.inl rfl)
    · exact guarded i bound false _ (Or.inr rfl)

theorem guardedPrefixMarks_closed (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    close (guardedBuffered n) (guardedPrefixMarks n k bits) = guardedPrefixMarks n k bits := by
  apply close_of_each_row_hit
  intro c hc
  have diff : rail (n, false) ≠ rail (n, true) := by simp [rail_eq]
  obtain ⟨l, lit, allowed⟩ := erase_hits n k bits cap _ diff c hc
  exact ⟨l, lit, (Finset.mem_erase.mp allowed).2⟩

theorem guardedPrefixMarks_fixed (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    (probeRound (guardedBuffered n) (guardedPrefixMarks n k bits)).1 = guardedPrefixMarks n k bits := by
  let f := guardedBuffered n
  let marks := guardedPrefixMarks n k bits
  apply fixed_of_supported f marks (guardedPrefixMarks_closed n k bits cap)
  intro v live s
  obtain ⟨_, pos, neg⟩ := mem_conflicts.mp live
  have notAnchor : v ≠ n := fun eq => by
    have sign := ((mem_guardedPrefixMarks n k bits cap v false).mp neg).2.1 eq
    simp at sign
  have diff : rail (v, !s) ≠ rail (n, true) := fun eq => notAnchor (rail_eq.mp eq).1
  rw [close_of_each_row_hit f _ (erase_hits n k bits cap _ diff)]
  apply Finset.mem_erase.mpr
  cases s
  · exact ⟨by simp [rail_eq], neg⟩
  · exact ⟨by simp [rail_eq], pos⟩

theorem guardedPrefixMarks_root (n : Nat) (bits : Nat → Bool) :
    prepare (guardedBuffered n) (allMarks (guardedBuffered n)) = guardedPrefixMarks n 0 bits := by
  let f := guardedBuffered n
  let marks := allMarks f
  change prepare f marks = guardedPrefixMarks n 0 bits
  generalize eq : prepare f marks = ready
  have stable : (probeRound f ready).1 = ready := by rw [← eq]; exact prepare_fixed f marks
  have sub : ready ⊆ marks := by rw [← eq]; exact prepare_subset f marks
  have negative : rail (n, false) ∉ ready := by
    apply fixed_missing_row stable (anchor_row n) false (by simp)
    intro w hw member
    have id := List.mem_singleton.mp hw
    subst w
    exact (Finset.mem_erase.mp member).1 rfl
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (sub hp)
    apply (mem_guardedPrefixMarks n 0 bits (Nat.zero_le _) v s).mpr
    refine ⟨(guardedBuffered_occurs n v).mp occurs, ?_, by omega⟩
    intro same
    subst v
    cases s
    · exact (negative hp).elim
    · rfl
  · rw [← eq]
    exact prepare_greatest f (guardedPrefixMarks_fixed n 0 bits (Nat.zero_le _))
      (guardedPrefixMarks_subset n 0 bits (Nat.zero_le _))

private theorem row_after_prefix_literal {n v : Nat} (early : v < n) {c : Clause Nat}
    (hc : c ∈ guardedBuffered n) {s : Bool} (literal : (v, s) ∈ c) :
    c = [(v, true), (n, true)] ∨ (n + 1, true) ∈ c ∨ (n + 2, true) ∈ c := by
  rcases List.mem_append.mp hc with old | added
  · rcases bufferedFamily_row_of_prefix_literal early old literal with ⟨_, rfl⟩ | rfl <;> simp
  · obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp added
    simp only [guardBlock, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl | rfl | rfl <;> simp

theorem guarded_prepared_projection_of_prefix_difference (n v : Nat) (early : v < n) (s : Bool)
    (source target : Finset Nat) (inside : source ⊆ allMarks (guardedBuffered n))
    (difference : source \ target ⊆ {rail (v, s)}) (other : rail (v, !s) ∉ source)
    (anchor : rail (n, false) ∉ source) (left : rail (n + 1, true) ∈ target)
    (right : rail (n + 2, true) ∈ target) :
    preparedProjectionCheck (guardedBuffered n) source target = true := by
  let f := guardedBuffered n
  let core := guardedBuffered_core n
  apply (preparedProjectionCheck_conditions f source target).mpr
  constructor
  · apply core.prepare_empty_if_hub_absent _ (Finset.sdiff_subset.trans inside) (v := n + 1) (Or.inl rfl) true
    intro hit
    have same := Finset.mem_singleton.mp (difference hit)
    have names := (rail_eq.mp same).1
    omega
  · intro c hc l hl t retained survives
    let allowed := source \ retainedHeads c target
    have here : rail (l.1, t) ∈ allowed := prepare_subset f allowed survives
    by_cases lost : ∃ w ∈ c, rail w ∈ source ∧ rail w ∉ target
    · obtain ⟨⟨w, q⟩, hw, belongs, missing⟩ := lost
      obtain ⟨names, signs⟩ := rail_eq.mp
        (Finset.mem_singleton.mp (difference (Finset.mem_sdiff.mpr ⟨belongs, missing⟩)))
      subst w
      subst q
      have none (u : Nat) (hub : u = n + 1 ∨ u = n + 2) (inRow : (u, true) ∈ c)
          (chosen : rail (u, true) ∈ target) : False := by
        have absent : rail (u, true) ∉ allowed := fun h => (Finset.mem_sdiff.mp h).2
          (mem_retainedHeads.mpr ⟨chosen, (u, true), inRow, rfl⟩)
        have zero := core.prepare_empty_if_hub_absent allowed (Finset.sdiff_subset.trans inside) hub true absent
        change rail (l.1, t) ∈ prepare f allowed at survives
        rw [zero] at survives
        exact Finset.notMem_empty _ survives
      rcases row_after_prefix_literal early hc hw with rfl | h | j
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · by_cases same : t = s
          · subst t
            exact missing retained
          · have opp : t = !s := by cases t <;> cases s <;> simp_all
            exact other (opp ▸ (Finset.mem_sdiff.mp here).1)
        · cases t
          · exact anchor (Finset.mem_sdiff.mp here).1
          · exact (Finset.mem_sdiff.mp here).2 (mem_retainedHeads.mpr ⟨retained, (n, true), by simp, rfl⟩)
      · exact none _ (Or.inl rfl) h left
      · exact none _ (Or.inr rfl) j right
    · have remembered : rail (l.1, t) ∈ close f allowed := prepare_subset_close f allowed survives
      obtain ⟨w, hw, belongs⟩ := (relaxed_safe_iff f _).mp (close_safe f allowed) c hc l hl t remembered
      have present : rail w ∈ allowed := close_subset f allowed belongs
      have keep : rail w ∈ target := by
        by_contra missing
        exact lost ⟨w, hw, (Finset.mem_sdiff.mp present).1, missing⟩
      exact (Finset.mem_sdiff.mp present).2 (mem_retainedHeads.mpr ⟨keep, w, hw, rfl⟩)

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.guardedBuffered_core
#print axioms AutarkyConflictSearch.guardedPrefixMarks_fixed
#print axioms AutarkyConflictSearch.guardedPrefixMarks_root
#print axioms AutarkyConflictSearch.guarded_prepared_projection_of_prefix_difference
