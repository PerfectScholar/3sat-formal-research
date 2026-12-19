import AutarkyProjectionSearch
import AutarkyComponentLower

/-! The buffered prefix can be discarded one branch at a time by projection. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

theorem buffered_projection_of_single_difference (n v : Nat) (early : v < n) (s : Bool)
    (source target : Finset Nat) (difference : source \ target ⊆ {rail (v, s)})
    (other : rail (v, !s) ∉ source) : projectionCheck (bufferedFamily n) source target = true := by
  let f := bufferedFamily n
  apply (projectionCheck_exact f source target).mpr
  intro selected below used safe
  have needs := (relaxed_safe_iff f selected).mp safe
  have lost {p : Nat} (member : p ∈ selected) (missing : p ∉ target) : p = rail (v, s) :=
    Finset.mem_singleton.mp (difference (Finset.mem_sdiff.mpr ⟨below member, missing⟩))
  have kept {p : Nat} (member : p ∈ selected) (different : p ≠ rail (v, s)) : p ∈ selected ∩ target := by
    apply Finset.mem_inter.mpr
    refine ⟨member, ?_⟩
    by_contra no
    exact different (lost member no)
  constructor
  · by_contra empty
    obtain ⟨p, picked⟩ := used
    have absent {q : Nat} (hq : q ∈ selected) : q ∉ target :=
      fun present => empty ⟨_, Finset.mem_inter.mpr ⟨hq, present⟩⟩
    have pivot : rail (v, s) ∈ selected := lost picked (absent picked) ▸ picked
    obtain ⟨w, hw, hit⟩ := needs _ (bufferedFamily_bridge_row n early.le (!s)) (v, !s) (by simp) s pivot
    have eq := lost hit (absent hit)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have equal := (rail_eq.mp eq).2
      cases s <;> simp at equal
    · have equal := (rail_eq.mp eq).1
      omega
    · have equal := (rail_eq.mp eq).1
      omega
  · apply (relaxed_safe_iff f _).mpr
    intro c hc l hl t chosen
    obtain ⟨w, hw, hit⟩ := needs c hc l hl t (Finset.mem_inter.mp chosen).1
    by_cases retain : rail w ∈ target
    · exact ⟨w, hw, Finset.mem_inter.mpr ⟨hit, retain⟩⟩
    have eq : rail w = rail (v, s) := lost hit retain
    obtain ⟨x, b⟩ := w
    obtain ⟨nameEq, signEq⟩ := rail_eq.mp eq
    subst x
    subst b
    have noPivot (z : Bool) : rail (v, z) ∉ selected ∩ target := by
      intro member
      by_cases equal : z = s
      · subst z
        exact retain (Finset.mem_inter.mp member).2
      · have opposite : z = !s := by cases z <;> cases s <;> simp_all
        exact other (opposite ▸ below (Finset.mem_inter.mp member).1)
    rcases bufferedFamily_row_of_prefix_literal early hc hw with ⟨rfl, rfl⟩ | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact (noPivot t chosen).elim
      · obtain ⟨u, hu, found⟩ := needs _ (bufferedFamily_anchor_row n) (n, true) (by simp) t
          (Finset.mem_inter.mp chosen).1
        obtain rfl := List.mem_singleton.mp hu
        exact ⟨(n, true), by simp, kept found (fun same => by have h := (rail_eq.mp same).1; omega)⟩
    · have core := needs _ (bufferedFamily_core_row n true true)
      have support : ∃ u ∈ [(n + 1, true), (n + 2, true)], rail u ∈ selected := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact (noPivot t chosen).elim
        · exact core (n + 1, true) (by simp) t (Finset.mem_inter.mp chosen).1
        · exact core (n + 2, true) (by simp) t (Finset.mem_inter.mp chosen).1
      obtain ⟨u, hu, found⟩ := support
      have notRemoved : rail u ≠ rail (v, s) := by
        intro same
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> have h := (rail_eq.mp same).1 <;> omega
      exact ⟨u, List.mem_cons_of_mem _ hu, kept found notRemoved⟩

private theorem sibling_difference (n k : Nat) (bits : Nat → Bool) :
    bufferedPrefixMarks n (k + 1) (Function.update bits k true) \
      bufferedPrefixMarks n (k + 1) (Function.update bits k false) ⊆ {rail (k, true)} := by
  intro p hp
  obtain ⟨sourceMark, notTo⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨v, _, s, rfl⟩ := mem_allMarks.mp (bufferedPrefixMarks_subset n _ _ sourceMark)
  obtain ⟨bound, anchor, phase⟩ := (mem_bufferedPrefixMarks n _ _ v s).mp sourceMark
  by_cases pivot : v = k
  · subst v
    have sign : s = true := by simpa using phase (Nat.lt_succ_self k)
    simpa only [sign] using (Finset.mem_singleton_self (rail (k, true)))
  · exfalso
    apply notTo
    apply (mem_bufferedPrefixMarks n _ _ v s).mpr
    exact ⟨bound, anchor, fun hv => by
      rw [Function.update_of_ne pivot]
      simpa only [Function.update_of_ne pivot] using phase hv⟩

theorem buffered_projection_prefix_step (n k : Nat) (bits : Nat → Bool) (early : k < n) :
    projectionStep (bufferedFamily n) (bufferedPrefixMarks n k bits) =
      .branch [bufferedPrefixMarks n (k + 1) (Function.update bits k false)] := by
  let f := bufferedFamily n
  let source := bufferedPrefixMarks n (k + 1) (Function.update bits k true)
  let target := bufferedPrefixMarks n (k + 1) (Function.update bits k false)
  have other : rail (k, !true) ∉ source := by
    intro member
    have sign := ((mem_bufferedPrefixMarks n _ _ k false).mp member).2.2 (Nat.lt_succ_self k)
    simp at sign
  have check : projectionCheck f source target = true :=
    buffered_projection_of_single_difference n k early true source target (sibling_difference n k bits) other
  rw [projectionStep_eq, bufferedFamily_componentStep n _ (bufferedPrefixMarks_subset n k bits),
    bufferedPrefixMarks_fork n k bits early]
  change Action.branch (projectionPrune f [target, source]).1 = Action.branch [target]
  simp only [projectionPruneWith, plainProjectionCheck, check, ite_true]

private theorem buffered_fixed_missing_hub (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (bufferedFamily n) allowed).1 = allowed)
    (sub : allowed ⊆ allMarks (bufferedFamily n)) {v : Nat} (hub : v = n + 1 ∨ v = n + 2)
    (s : Bool) (absent : rail (v, s) ∉ allowed) : allowed = ∅ := by
  by_contra nonempty
  obtain ⟨left, right⟩ := bufferedFamily_hubs_of_nonempty n allowed stable sub
    (Finset.nonempty_iff_ne_empty.mpr nonempty)
  rcases hub with rfl | rfl
  · exact absent (left s)
  · exact absent (right s)

private theorem buffered_prepared_hub_drop (n : Nat) (initial : Finset Nat)
    (inside : initial ⊆ allMarks (bufferedFamily n)) {v : Nat} (hub : v = n + 1 ∨ v = n + 2) (s : Bool) :
    let f := bufferedFamily n
    prepare f (close f (initial.erase (rail (v, s)))) = ∅ := by
  let f := bufferedFamily n
  let mark := rail (v, s)
  let reduced := initial.erase mark
  let input := close f reduced
  change prepare f input = ∅
  generalize normalized : prepare f input = child
  have beforeClosed : input ⊆ reduced := close_subset f reduced
  have beforePrepare : child ⊆ input := by rw [← normalized]; exact prepare_subset f input
  have below : child ⊆ reduced := beforePrepare.trans beforeClosed
  have absent : mark ∉ child := fun kept => by
    have erased : mark ∈ initial.erase mark := below kept
    exact (Finset.mem_erase.mp erased).1 rfl
  have stable : (probeRound f child).1 = child := by rw [← normalized]; exact prepare_fixed f input
  have all : child ⊆ allMarks f := below.trans ((Finset.erase_subset mark initial).trans inside)
  exact buffered_fixed_missing_hub n child stable all (v := v) hub s absent

private theorem buffered_probe_terminal (n : Nat) (bits : Nat → Bool) :
    probeMemoStep (bufferedFamily n) (bufferedPrefixMarks n n bits) = .branch [∅, ∅] := by
  let f := bufferedFamily n
  let root := bufferedPrefixMarks n n bits
  have closed : close f root = root := bufferedPrefixMarks_closed n n bits le_rfl
  have prepped : prepare f root = root := bufferedPrefixMarks_prepared n n bits le_rfl
  have hub (s : Bool) : rail (n + 1, s) ∈ root :=
    (mem_bufferedPrefixMarks n n bits _ _).mpr ⟨by omega, by omega, by omega⟩
  have used : root.Nonempty := ⟨_, hub true⟩
  have active : ∃ v, pickConflict f root = some v := by
    cases h : pickConflict f root with
    | none =>
      have contradictory := ((pick_none_iff f root).mp h) (n + 1) ((bufferedFamily_occurs n _).mpr (by omega))
      exact (contradictory ⟨hub true, hub false⟩).elim
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, picked⟩ := active
  obtain ⟨occurs, pos, neg⟩ := mem_conflicts.mp (pick_mem picked)
  have bound := (bufferedFamily_occurs n v).mp occurs
  have central : v = n + 1 ∨ v = n + 2 := by
    have earlier (hv : v < n) : False := by
      have p := ((mem_bufferedPrefixMarks n n bits v true).mp pos).2.2 hv
      have q := ((mem_bufferedPrefixMarks n n bits v false).mp neg).2.2 hv
      exact (by decide : true ≠ false) (p.trans q.symm)
    have noAnchor (eq : v = n) : False := by
      have contradiction := ((mem_bufferedPrefixMarks n n bits v false).mp neg).2.1 eq
      simp at contradiction
    have lower : n < v := lt_of_le_of_ne (Nat.le_of_not_gt earlier) (Ne.symm noAnchor)
    omega
  have gone (s : Bool) : prepare f (close f (root.erase (rail (v, s)))) = ∅ :=
    buffered_prepared_hub_drop n root (bufferedPrefixMarks_subset n n bits) central s
  have left : prepare f (close f (root.erase (original v))) = ∅ := gone true
  have right : prepare f (close f (root.erase (complement v))) = ∅ := gone false
  have step : memoStep f root =
      .branch [close f (root.erase (original v)), close f (root.erase (complement v))] := by
    simp only [memoStep, closed, used, ite_true, picked]
  change probeMemoStep f root = _
  rw [probeMemoStep_eq, prepped, step]
  simp only [List.map_cons, List.map_nil, left, right]

theorem buffered_projection_terminal_step (n : Nat) (bits : Nat → Bool) :
    projectionStep (bufferedFamily n) (bufferedPrefixMarks n n bits) = .branch [∅] := by
  let f := bufferedFamily n
  have check : projectionCheck f ∅ ∅ = true := by
    apply (projectionCheck_exact f _ _).mpr
    rintro marks sub ⟨p, used⟩ _
    exact (Finset.notMem_empty p (sub used)).elim
  rw [projectionStep_eq, bufferedFamily_componentStep n _ (bufferedPrefixMarks_subset n n bits),
    buffered_probe_terminal]
  change Action.branch (projectionPrune f [∅, ∅]).1 = Action.branch [∅]
  simp only [projectionPruneWith, plainProjectionCheck, check, ite_true]

private theorem empty_step (f : CNF Nat) : projectionStep f ∅ = .answer false := by
  have prep : prepare f ∅ = ∅ := Finset.Subset.antisymm (prepare_subset f _) (Finset.empty_subset _)
  have closed : close f ∅ = ∅ := Finset.Subset.antisymm (close_subset f _) (Finset.empty_subset _)
  rw [projectionStep_eq]
  simp [componentStep, prep, componentList, probeMemoStep_eq, memoStep, closed]

theorem buffered_projection_trace_bound (n fuel : Nat) :
    (callTrace (projectionStep (bufferedFamily n)) fuel []
      [prepare (bufferedFamily n) (allMarks (bufferedFamily n))]).length ≤ n + 2 := by
  let f := bufferedFamily n
  have bounded (remaining : Nat) (done : List (Finset Nat)) (k : Nat) (bits : Nat → Bool) (cap : k ≤ n) :
      (callTrace (projectionStep f) remaining done [bufferedPrefixMarks n k bits]).length ≤ n - k + 2 := by
    induction remaining generalizing done k bits with
    | zero => simp [callTrace, runLogged]
    | succ remaining ih =>
      let current := bufferedPrefixMarks n k bits
      change (callTrace (projectionStep f) (remaining + 1) done [current]).length ≤ n - k + 2
      by_cases early : k < n
      · let next := bufferedPrefixMarks n (k + 1) (Function.update bits k false)
        have step : projectionStep f current = .branch [next] := buffered_projection_prefix_step n k bits early
        by_cases seen : next ∈ (current :: done) ++ ([] : List (Finset Nat))
        · simp only [callTrace, runLogged, step, discover, seen, ite_true, List.length_cons, List.length_nil]
          omega
        · have later := ih (current :: done) (k + 1) (Function.update bits k false) early
          change (callTrace (projectionStep f) remaining (current :: done) [next]).length ≤ _ at later
          simp only [callTrace, runLogged, step, discover, seen, ite_false, List.length_cons] at later ⊢
          omega
      · have eq : k = n := by omega
        subst k
        have step : projectionStep f current = .branch [∅] := buffered_projection_terminal_step n bits
        by_cases seen : (∅ : Finset Nat) ∈ (current :: done) ++ ([] : List (Finset Nat))
        · simp only [callTrace, runLogged, step, discover, seen, ite_true, List.length_cons, List.length_nil]
          omega
        · cases remaining <;>
            simp only [callTrace, runLogged, step, discover, seen, ite_false, empty_step f,
              List.length_cons, List.length_nil] <;> omega
  rw [bufferedPrefixMarks_root n (fun _ => false)]
  simpa using bounded fuel [] 0 (fun _ => false) (Nat.zero_le n)

theorem buffered_projection_charge_bound (n fuel : Nat) :
    projectionTraceCharge (bufferedFamily n) fuel (prepare (bufferedFamily n) (allMarks (bufferedFamily n))) ≤
      (n + 2) * (2 * (3 * n + 8)) := by
  have charge := projectionTraceCharge_le (bufferedFamily n) fuel
    (prepare (bufferedFamily n) (allMarks (bufferedFamily n)))
  have bound := charge.trans (Nat.mul_le_mul_right _ (buffered_projection_trace_bound n fuel))
  simpa [projectionAllowance, bufferedFamily_size, Nat.add_assoc] using bound

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.buffered_projection_of_single_difference
#print axioms AutarkyConflictSearch.buffered_projection_trace_bound
#print axioms AutarkyConflictSearch.buffered_projection_charge_bound
