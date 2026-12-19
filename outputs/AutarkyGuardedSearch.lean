import AutarkyGuardedProjection

/-! Every prefix level of the guarded family has a single retained branch. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

private theorem guarded_component_step (n k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
    componentStep (guardedBuffered n) (guardedPrefixMarks n k bits) =
      probeMemoStep (guardedBuffered n) (guardedPrefixMarks n k bits) := by
  let f := guardedBuffered n
  let marks := guardedPrefixMarks n k bits
  have ready : prepare f marks = marks :=
    prepare_of_fixed f marks (guardedPrefixMarks_fixed n k bits cap)
  have one : liveComponents f marks = {marks} := (guardedBuffered_core n).one_component _
    (guardedPrefixMarks_subset n k bits cap)
    (fun s => (guardedPrefixMarks_core n k bits cap s).1)
    (fun s => (guardedPrefixMarks_core n k bits cap s).2)
  have list := componentList_singleton_of_components one
  change componentStep f marks = probeMemoStep f marks
  simp [componentStep, ready, list]

private theorem guarded_pick_of_buffered (n k : Nat) (bits : Nat → Bool) {v : Nat}
    (found : pickConflict (bufferedFamily n) (bufferedPrefixMarks n k bits) = some v) :
    pickConflict (guardedBuffered n) (guardedPrefixMarks n k bits) = some v := by
  let old := bufferedPrefixMarks n k bits
  let marks := guardedPrefixMarks n k bits
  let plain := fun w => decide (original w ∈ old ∧ complement w ∈ old)
  let current := fun w => decide (original w ∈ marks ∧ complement w ∈ marks)
  have same : (bufferedFamily n).vars.find? current = (bufferedFamily n).vars.find? plain := by
    apply List.find?_congr
    intro w hw
    have bound := (bufferedFamily_occurs n w).mp hw
    have negative : rail (w, false) ∉ extraGuardMarks n := fun hp => by
      have lower := ((mem_extraGuardMarks n w false).mp hp).1
      omega
    have positive : rail (w, true) ∉ extraGuardMarks n := fun hp => by
      have lower := ((mem_extraGuardMarks n w true).mp hp).1
      omega
    change decide (rail (w, true) ∈ guardedPrefixMarks n k bits ∧ rail (w, false) ∈ guardedPrefixMarks n k bits) =
      decide (rail (w, true) ∈ old ∧ rail (w, false) ∈ old)
    simp only [guardedPrefixMarks, Finset.mem_union, negative, positive, or_false]
    rfl
  obtain ⟨added, append⟩ := guardedBuffered_append n
  have vars : (guardedBuffered n).vars = (bufferedFamily n).vars ++ added.vars := by rw [append]; simp [CNF.vars]
  change (guardedBuffered n).vars.find? current = some v
  change (bufferedFamily n).vars.find? plain = some v at found
  rw [vars, List.find?_append, same, found]
  rfl

private theorem guarded_erase (n k : Nat) (bits : Nat → Bool) (early : k < n) (s : Bool) :
    (guardedPrefixMarks n k bits).erase (rail (k, !s)) =
      guardedPrefixMarks n (k + 1) (Function.update bits k s) := by
  unfold guardedPrefixMarks
  have missing : rail (k, !s) ∉ extraGuardMarks n := by
    intro keep
    have lower := ((mem_extraGuardMarks n k (!s)).mp keep).1
    omega
  rw [Finset.erase_union_distrib, bufferedPrefixMarks_erase, Finset.erase_eq_of_notMem missing]

theorem guarded_probe_fork (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    probeMemoStep (guardedBuffered n) (guardedPrefixMarks n k bits) =
      .branch [guardedPrefixMarks n (k + 1) (Function.update bits k false),
        guardedPrefixMarks n (k + 1) (Function.update bits k true)] := by
  let f := guardedBuffered n
  let marks := guardedPrefixMarks n k bits
  have used : marks.Nonempty := ⟨_, (guardedPrefixMarks_core n k bits early.le true).1⟩
  have closed : close f marks = marks := guardedPrefixMarks_closed n k bits early.le
  have ready : prepare f marks = marks := prepare_of_fixed f _ (guardedPrefixMarks_fixed n k bits early.le)
  have pick : pickConflict f marks = some k := guarded_pick_of_buffered n k bits (bufferedPrefixMarks_pick n k bits early)
  have raw : memoStep f marks =
      .branch [close f (marks.erase (original k)), close f (marks.erase (complement k))] := by
    simp only [memoStep, closed, used, ite_true, pick]
  have cooked (s : Bool) :
      prepare f (close f (marks.erase (rail (k, !s)))) =
        guardedPrefixMarks n (k + 1) (Function.update bits k s) := by
    have erase : marks.erase (rail (k, !s)) = guardedPrefixMarks n (k + 1) (Function.update bits k s) :=
      guarded_erase n k bits early s
    rw [erase, guardedPrefixMarks_closed n (k + 1) _ early]
    exact prepare_of_fixed f _ (guardedPrefixMarks_fixed n (k + 1) _ early)
  have neg : prepare f (close f (marks.erase (original k))) =
      guardedPrefixMarks n (k + 1) (Function.update bits k false) := cooked false
  have pos : prepare f (close f (marks.erase (complement k))) =
      guardedPrefixMarks n (k + 1) (Function.update bits k true) := cooked true
  change probeMemoStep f marks = _
  rw [probeMemoStep_eq, ready, raw]
  simp only [List.map_cons, List.map_nil, neg, pos]

private theorem successor_difference (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    guardedPrefixMarks n (k + 1) (Function.update bits k true) \
      guardedPrefixMarks n (k + 1) (Function.update bits k false) ⊆ {rail (k, true)} := by
  intro p hp
  obtain ⟨side, opposite⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨w, _, s, rfl⟩ := mem_allMarks.mp (guardedPrefixMarks_subset n _ _ early side)
  obtain ⟨bound, anchor, phase⟩ := (mem_guardedPrefixMarks n _ _ early w s).mp side
  by_cases same : w = k
  · subst w
    have sign : s = true := by simpa using phase (Nat.lt_succ_self k)
    simpa only [sign] using Finset.mem_singleton_self (rail (k, true))
  · exfalso
    apply opposite
    apply (mem_guardedPrefixMarks n _ _ early w s).mpr
    exact ⟨bound, anchor, fun hw => by
      rw [Function.update_of_ne same]
      simpa only [Function.update_of_ne same] using phase hw⟩

theorem guarded_prepared_prefix_step (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    preparedProjectionStep (guardedBuffered n) (guardedPrefixMarks n k bits) =
      .branch [guardedPrefixMarks n (k + 1) (Function.update bits k false)] := by
  let f := guardedBuffered n
  let source := guardedPrefixMarks n (k + 1) (Function.update bits k true)
  let target := guardedPrefixMarks n (k + 1) (Function.update bits k false)
  have other : rail (k, !true) ∉ source := by
    intro neg
    have phase := ((mem_guardedPrefixMarks n _ _ early k false).mp neg).2.2 (Nat.lt_succ_self k)
    simp at phase
  have anchor : rail (n, false) ∉ source := by
    intro neg
    have phase := ((mem_guardedPrefixMarks n _ _ early n false).mp neg).2.1 rfl
    contradiction
  have hubs : rail (n + 1, true) ∈ target ∧ rail (n + 2, true) ∈ target :=
    guardedPrefixMarks_core n _ _ early true
  have check : preparedProjectionCheck f source target = true :=
    guarded_prepared_projection_of_prefix_difference n k early true source target
      (guardedPrefixMarks_subset n _ _ early) (successor_difference n k bits early)
      other anchor hubs.1 hubs.2
  change projectionStepWith f (chargedPreparedProjection f) (guardedPrefixMarks n k bits) = Action.branch [target]
  rw [projectionStepWith_eq, guarded_component_step n k bits early.le, guarded_probe_fork n k bits early]
  change Action.branch (projectionPruneWith (chargedPreparedProjection f) [target, source]).1 = Action.branch [target]
  rw [projectionPruneWith_pair, chargedPreparedProjection_answer f source target, check]
  rfl

private theorem guarded_terminal_probe (n : Nat) (bits : Nat → Bool) :
    probeMemoStep (guardedBuffered n) (guardedPrefixMarks n n bits) = .branch [∅, ∅] := by
  let f := guardedBuffered n
  let marks := guardedPrefixMarks n n bits
  let old := bufferedPrefixMarks n n bits
  have oldLeft (s : Bool) : rail (n + 1, s) ∈ old :=
    (mem_bufferedPrefixMarks n n bits _ s).mpr
      ⟨by omega, fun h => (show False by omega).elim, fun h => (show False by omega).elim⟩
  have found : ∃ v, pickConflict (bufferedFamily n) old = some v := by
    cases picked : pickConflict (bufferedFamily n) old with
    | none =>
      have consistent := (pick_none_iff (bufferedFamily n) old).mp picked
      have occurs := (bufferedFamily_occurs n (n + 1)).mpr (by omega)
      exact (consistent _ occurs ⟨oldLeft true, oldLeft false⟩).elim
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := found
  obtain ⟨occurs, pos, neg⟩ := mem_conflicts.mp (pick_mem hv)
  have bound := (bufferedFamily_occurs n v).mp occurs
  have early : ¬v < n := by
    intro below
    have p := ((mem_bufferedPrefixMarks n n bits v true).mp pos).2.2 below
    have q := ((mem_bufferedPrefixMarks n n bits v false).mp neg).2.2 below
    exact (by decide : true ≠ false) (p.trans q.symm)
  have anchor : v ≠ n := by
    intro same
    have impossible := ((mem_bufferedPrefixMarks n n bits v false).mp neg).2.1 same
    contradiction
  have coreName : v = n + 1 ∨ v = n + 2 := by omega
  have pick : pickConflict f marks = some v := guarded_pick_of_buffered n n bits hv
  have prep : prepare f marks = marks := prepare_of_fixed f _ (guardedPrefixMarks_fixed n n bits le_rfl)
  have closed : close f marks = marks := guardedPrefixMarks_closed n n bits le_rfl
  have used : marks.Nonempty := ⟨_, (guardedPrefixMarks_core n n bits le_rfl true).1⟩
  have raw : memoStep f marks =
      .branch [close f (marks.erase (original v)), close f (marks.erase (complement v))] := by
    simp only [memoStep, closed, used, ite_true, pick]
  have remove (s : Bool) :
      prepare f (close f (marks.erase (rail (v, s)))) = ∅ :=
    (guardedBuffered_core n).prepare_after_hub_erase marks (guardedPrefixMarks_subset n n bits le_rfl) coreName s
  have left : prepare f (close f (marks.erase (original v))) = ∅ := remove true
  have right : prepare f (close f (marks.erase (complement v))) = ∅ := remove false
  change probeMemoStep f marks = _
  rw [probeMemoStep_eq, prep, raw]
  simp only [List.map_cons, List.map_nil, left, right]

theorem guarded_prepared_terminal_step (n : Nat) (bits : Nat → Bool) :
    preparedProjectionStep (guardedBuffered n) (guardedPrefixMarks n n bits) = .branch [∅] := by
  let f := guardedBuffered n
  have check : preparedProjectionCheck f ∅ ∅ = true := by
    apply (preparedProjectionCheck_conditions f _ _).mpr
    refine ⟨?_, ?_⟩
    · exact Finset.Subset.antisymm (prepare_subset f _ |>.trans Finset.sdiff_subset) (Finset.empty_subset _)
    · intro _ _ _ _ _ present
      exact (Finset.notMem_empty _ present).elim
  change projectionStepWith f (chargedPreparedProjection f) (guardedPrefixMarks n n bits) = Action.branch [∅]
  rw [projectionStepWith_eq, guarded_component_step n n bits le_rfl, guarded_terminal_probe]
  change Action.branch (projectionPruneWith (chargedPreparedProjection f) [∅, ∅]).1 = Action.branch [∅]
  rw [projectionPruneWith_pair, chargedPreparedProjection_answer f ∅ ∅, check]
  rfl

private theorem empty_step (f : CNF Nat) : preparedProjectionStep f ∅ = .answer false := by
  have prep : prepare f ∅ = ∅ := Finset.Subset.antisymm (prepare_subset f _) (Finset.empty_subset _)
  have closed : close f ∅ = ∅ := Finset.Subset.antisymm (close_subset f _) (Finset.empty_subset _)
  change projectionStepWith f (chargedPreparedProjection f) ∅ = Action.answer false
  rw [projectionStepWith_eq]
  simp [componentStep, prep, componentList, probeMemoStep_eq, memoStep, closed]

theorem guarded_prepared_trace_bound (n fuel : Nat) :
    (callTrace (preparedProjectionStep (guardedBuffered n)) fuel []
      [prepare (guardedBuffered n) (allMarks (guardedBuffered n))]).length ≤ n + 2 := by
  let f := guardedBuffered n
  have bounded (remaining : Nat) (done : List (Finset Nat)) (k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
      (callTrace (preparedProjectionStep f) remaining done [guardedPrefixMarks n k bits]).length ≤ n - k + 2 := by
    induction remaining generalizing done k bits with
    | zero => simp [callTrace, runLogged]
    | succ remaining ih =>
      let current := guardedPrefixMarks n k bits
      change (callTrace (preparedProjectionStep f) (remaining + 1) done [current]).length ≤ n - k + 2
      by_cases early : k < n
      · let next := guardedPrefixMarks n (k + 1) (Function.update bits k false)
        have step : preparedProjectionStep f current = .branch [next] := guarded_prepared_prefix_step n k bits early
        by_cases seen : next ∈ (current :: done) ++ ([] : List (Finset Nat))
        · simp only [callTrace, runLogged, step, discover, seen, ite_true, List.length_cons, List.length_nil]
          omega
        · have later := ih (current :: done) (k + 1) (Function.update bits k false) early
          change (callTrace (preparedProjectionStep f) remaining (current :: done) [next]).length ≤ _ at later
          simp only [callTrace, runLogged, step, discover, seen, ite_false, List.length_cons] at later ⊢
          omega
      · have eq : k = n := by omega
        subst k
        have step : preparedProjectionStep f current = .branch [∅] := guarded_prepared_terminal_step n bits
        by_cases seen : (∅ : Finset Nat) ∈ (current :: done) ++ ([] : List (Finset Nat))
        · simp only [callTrace, runLogged, step, discover, seen, ite_true, List.length_cons, List.length_nil]
          omega
        · cases remaining <;>
            simp only [callTrace, runLogged, step, discover, seen, ite_false, empty_step f,
              List.length_cons, List.length_nil] <;> omega
  rw [guardedPrefixMarks_root n (fun _ => false)]
  simpa using bounded fuel [] 0 (fun _ => false) (Nat.zero_le n)

theorem guarded_prepared_rejects (n : Nat) :
    let f := guardedBuffered n
    let root := prepare f (allMarks f)
    explore (preparedProjectionStep f) (2 ^ root.card) [] [root] = some false := by
  let f := guardedBuffered n
  let root := prepare f (allMarks f)
  obtain ⟨answer, ran, correct⟩ := preparedProjectionExplore_correct f root
  cases answer
  · exact ran
  · exact ((guardedBuffered_core n).no_autarky ((feasible_iff_autarky f).mp
      (feasible_mono (prepare_subset f _) (correct.mp rfl)))).elim

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.guarded_prepared_prefix_step
#print axioms AutarkyConflictSearch.guarded_prepared_trace_bound
#print axioms AutarkyConflictSearch.guarded_prepared_rejects
