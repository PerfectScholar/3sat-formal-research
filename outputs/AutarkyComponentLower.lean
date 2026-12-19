import AutarkyComponentSearch
import AutarkyProbeLower

/-! The earlier buffered family stays inside a single directed support component. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset Relation

theorem fixed_missing_row {f : CNF Nat} {allowed : Finset Nat}
    (stable : (probeRound f allowed).1 = allowed) {c : Clause Nat} (row : c ∈ f)
    {v : Nat} (s : Bool) (touch : (v, !s) ∈ c)
    (misses : ∀ w ∈ c, rail w ∉ allowed.erase (rail (v, !s))) :
    rail (v, s) ∉ allowed := by
  have occurs : v ∈ f.vars := CNF.mem_vars.mpr ⟨c, row, !s, touch⟩
  apply fixed_excludes f allowed stable occurs s
  intro inside
  obtain ⟨w, hw, support⟩ := (relaxed_safe_iff _ _).mp (close_safe f _) c row (v, !s) touch s inside
  exact misses w hw (close_subset f _ support)

private theorem without_right_signs (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (bufferedFamily n) allowed).1 = allowed)
    {s : Bool} (missing : rail (n + 1, s) ∉ allowed) (t : Bool) : rail (n + 2, t) ∉ allowed := by
  apply fixed_missing_row stable (bufferedFamily_core_row n s (!t)) t (List.mem_cons_of_mem _ (by simp))
  intro w hw used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact missing (Finset.mem_erase.mp used).2
  · exact (Finset.mem_erase.mp used).1 rfl

private theorem without_left_signs (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (bufferedFamily n) allowed).1 = allowed)
    {t : Bool} (missing : rail (n + 2, t) ∉ allowed) (s : Bool) : rail (n + 1, s) ∉ allowed := by
  apply fixed_missing_row stable (bufferedFamily_core_row n (!s) t) s (List.mem_cons_self ..)
  intro w hw used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (Finset.mem_erase.mp used).1 rfl
  · exact missing (Finset.mem_erase.mp used).2

theorem bufferedFamily_hubs_of_nonempty (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (bufferedFamily n) allowed).1 = allowed)
    (sub : allowed ⊆ allMarks (bufferedFamily n)) (used : allowed.Nonempty) :
    (∀ s : Bool, rail (n + 1, s) ∈ allowed) ∧ (∀ s : Bool, rail (n + 2, s) ∈ allowed) := by
  have left (s : Bool) : rail (n + 1, s) ∈ allowed := by
    by_contra missing
    have noRight := without_right_signs n allowed stable missing
    have noLeft := without_left_signs n allowed stable (noRight true)
    obtain ⟨p, hp⟩ := used
    obtain ⟨v, occurs, t, rfl⟩ := mem_allMarks.mp (sub hp)
    have bound := (bufferedFamily_occurs n v).mp occurs
    by_cases source : v ≤ n
    · have absent : rail (v, t) ∉ allowed := by
        apply fixed_missing_row stable (bufferedFamily_bridge_row n source (!t)) t (List.mem_cons_self ..)
        intro w hw inside
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact (Finset.mem_erase.mp inside).1 rfl
        · exact noLeft true (Finset.mem_erase.mp inside).2
        · exact noRight true (Finset.mem_erase.mp inside).2
      exact absent hp
    · have hub : v = n + 1 ∨ v = n + 2 := by omega
      rcases hub with rfl | rfl
      · exact noLeft t hp
      · exact noRight t hp
  exact ⟨left, fun s => by
    by_contra missing
    exact without_left_signs n allowed stable missing true (left true)⟩

private theorem rail_inj : Function.Injective rail := by
  rintro ⟨v, s⟩ ⟨w, t⟩ eq
  cases s <;> cases t <;> simp [rail, original, complement] at eq ⊢ <;> omega

theorem edge_from_row {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f)
    {v w : Nat} {s t : Bool} (touch : (v, !s) ∈ c) (target : (w, t) ∈ c)
    (absent : (v, s) ∉ c) : dependencyEdge f (rail (v, s)) (rail (w, t)) = true := by
  apply (dependencyEdge_iff f _ _).mpr
  exact ⟨c, hc, ⟨(v, !s), touch, by simp⟩, fun l hl same => absent (rail_inj same ▸ hl),
    ⟨(w, t), target, rfl⟩⟩

private theorem through_hubs (n : Nat) (allowed : Finset Nat)
    (sub : allowed ⊆ allMarks (bufferedFamily n))
    (left : ∀ s : Bool, rail (n + 1, s) ∈ allowed) (right : ∀ s : Bool, rail (n + 2, s) ∈ allowed)
    {p : Nat} (hp : p ∈ allowed) :
    DependencyPath (bufferedFamily n) allowed (rail (n + 1, true)) p ∧
      DependencyPath (bufferedFamily n) allowed p (rail (n + 1, true)) := by
  have lr (s t : Bool) : DependencyPath (bufferedFamily n) allowed (rail (n + 1, s)) (rail (n + 2, t)) := by
    apply dependencyPath_edge (left s) (right t)
    apply edge_from_row (bufferedFamily_core_row n (!s) t) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (by simp))
    cases s <;> simp
  have rl (s t : Bool) : DependencyPath (bufferedFamily n) allowed (rail (n + 2, s)) (rail (n + 1, t)) := by
    apply dependencyPath_edge (right s) (left t)
    apply edge_from_row (bufferedFamily_core_row n t (!s)) (List.mem_cons_of_mem _ (by simp)) (List.mem_cons_self ..)
    cases s <;> simp
  have viaRight (s t : Bool) : DependencyPath (bufferedFamily n) allowed (rail (n + 1, s)) (rail (n + 1, t)) :=
    (lr s true).trans (rl true t)
  obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (sub hp)
  have bound := (bufferedFamily_occurs n v).mp occurs
  by_cases small : v ≤ n
  · have earlierLeft : v ≠ n + 1 := by omega
    have earlierRight : v ≠ n + 2 := by omega
    have into : DependencyPath (bufferedFamily n) allowed (rail (v, s)) (rail (n + 1, true)) := by
      apply dependencyPath_edge hp (left true)
      apply edge_from_row (bufferedFamily_bridge_row n small (!s)) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases s <;> simp [earlierLeft, earlierRight]
    have out : DependencyPath (bufferedFamily n) allowed (rail (n + 1, false)) (rail (v, s)) := by
      apply dependencyPath_edge (left false) hp
      apply edge_from_row (bufferedFamily_bridge_row n small s) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..)
      simp [Ne.symm earlierLeft]
    exact ⟨(viaRight true false).trans out, into⟩
  · have hub : v = n + 1 ∨ v = n + 2 := by omega
    rcases hub with rfl | rfl
    · exact ⟨viaRight true s, viaRight s true⟩
    · exact ⟨lr true s, rl s true⟩

theorem bufferedFamily_one_component (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (bufferedFamily n) allowed).1 = allowed)
    (sub : allowed ⊆ allMarks (bufferedFamily n)) (used : allowed.Nonempty) :
    liveComponents (bufferedFamily n) allowed = {allowed} := by
  let f := bufferedFamily n
  let anchor := rail (n + 1, true)
  obtain ⟨left, right⟩ := bufferedFamily_hubs_of_nonempty n allowed stable sub used
  have pivot : anchor ∈ allowed := left true
  have keeps (p : Nat) (hp : p ∈ allowed) : p ∈ liveComponent f allowed anchor := by
    obtain ⟨forward, backward⟩ := through_hubs n allowed sub left right hp
    exact (mem_liveComponent pivot).mpr ⟨hp, forward, backward⟩
  have whole : liveComponent f allowed anchor = allowed :=
    Finset.Subset.antisymm (liveComponent_subset pivot) keeps
  ext c
  constructor
  · intro member
    obtain ⟨p, hp, same⟩ := Finset.mem_image.mp member
    exact Finset.mem_singleton.mpr (same.symm.trans ((liveComponent_eq_of_mem pivot (keeps p hp)).trans whole))
  · intro member
    have same := Finset.mem_singleton.mp member
    exact Finset.mem_image.mpr ⟨anchor, pivot, whole.trans same.symm⟩

theorem bufferedFamily_componentStep (n : Nat) (allowed : Finset Nat)
    (sub : allowed ⊆ allMarks (bufferedFamily n)) :
    componentStep (bufferedFamily n) allowed = probeMemoStep (bufferedFamily n) allowed := by
  let f := bufferedFamily n
  let root := prepare f allowed
  have few : (liveComponents f root).card < 2 := by
    by_cases used : root.Nonempty
    · have whole : liveComponents f root = {root} :=
        bufferedFamily_one_component n root (prepare_fixed f allowed) ((prepare_subset f allowed).trans sub) used
      rw [whole, Finset.card_singleton]
      decide
    · have empty : root = ∅ := Finset.not_nonempty_iff_eq_empty.mp used
      simp [empty, liveComponents]
  have noSplit : ¬ 2 ≤ (componentList f root).length := by
    rw [length_componentList]
    exact Nat.not_le_of_lt few
  change (if 2 ≤ (componentList f root).length then .branch (componentList f root) else probeMemoStep f allowed) =
    probeMemoStep f allowed
  simp [noSplit]

theorem componentList_singleton_of_components {f : CNF Nat} {root : Finset Nat}
    (one : liveComponents f root = {root}) : componentList f root = [root] := by
  have count : (componentList f root).length = 1 := by rw [length_componentList, one, Finset.card_singleton]
  cases h : componentList f root with
  | nil => simp [h] at count
  | cons c rest =>
    have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa [h] using count)
    have inList : c ∈ componentList f root := by simp [h]
    have inside := mem_componentList.mp inList
    rw [one] at inside
    simp [empty, Finset.mem_singleton.mp inside]

/-- This obstruction survives directed decomposition at every reachable state. -/
theorem bufferedFamily_componentExpansions_lower (n : Nat) :
    2 ^ n ≤ componentExpansions (bufferedFamily n) := by
  let f := bufferedFamily n
  let root := prepare f (allMarks f)
  have one : liveComponents f root = {root} :=
    bufferedFamily_one_component n root (prepare_fixed f _) (prepare_subset f _)
      (bufferedFamily_prepared_nonempty n)
  have listEq : componentList f root = [root] := componentList_singleton_of_components one
  obtain ⟨answer, ran, correct⟩ := componentExplore_correct f root
  have rejected : explore (componentStep f) (2 ^ root.card) [] [root] = some false := by
    cases answer
    · exact ran
    · exact (bufferedFamily_no_autarky n
        ((feasible_iff_autarky f).mp (feasible_mono (prepare_subset f _) (correct.mp rfl)))).elim
  have lower := bufferedFamily_keys_lower_of_step_agreement n (2 ^ root.card)
    (componentStep f) (bufferedFamily_componentStep n) rejected
  change 2 ^ n ≤ ((componentList f root).map (fun c => (callTrace (componentStep f) (2 ^ c.card) [] [c]).length)).sum
  simpa only [listEq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using lower

private theorem mark_witness_card (f : CNF Nat) (allowed : Finset Nat)
    (inside : allowed ⊆ allMarks f) (works : Feasible f allowed) :
    ∃ used : Finset Nat, ∃ value : Nat → Bool,
      used ⊆ f.vars.toFinset ∧ used.Nonempty ∧ Autarky f used value ∧ used.card ≤ allowed.card := by
  obtain ⟨selected, within, nonempty, safe, consistent⟩ := works
  let value := fun v => decide (original v ∈ selected)
  let used := f.vars.toFinset.filter fun v => original v ∈ selected ∨ complement v ∈ selected
  have realization (l : Literal Nat) (occurs : l.1 ∈ f.vars) (marked : rail l ∈ selected) :
      l.1 ∈ used ∧ value l.1 = l.2 := by
    rcases l with ⟨v, s⟩
    cases s
    · have negative : complement v ∈ selected := marked
      have absent : original v ∉ selected := fun positive => consistent v occurs ⟨positive, negative⟩
      exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs, Or.inr negative⟩, by simp [value, absent]⟩
    · have positive : original v ∈ selected := marked
      exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs, Or.inl positive⟩, by simp [value, positive]⟩
  have hasName : used.Nonempty := by
    obtain ⟨p, hp⟩ := nonempty
    obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp (inside (within hp))
    exact ⟨v, (realization (v, s) occurs hp).1⟩
  refine ⟨used, value, Finset.filter_subset _ _, hasName, ?_, ?_⟩
  · intro c hc hit
    obtain ⟨l, hl, present⟩ := hit
    have demands := (relaxed_safe_iff f selected).mp safe c hc l hl
    obtain ⟨w, hw, hmark⟩ : ∃ w ∈ c, rail w ∈ selected := by
      rcases (Finset.mem_filter.mp present).2 with pos | neg
      · exact demands true pos
      · exact demands false neg
    have named := realization w (CNF.mem_vars.mpr ⟨c, hc, w.2, hw⟩) hmark
    exact ⟨w, hw, named.1, named.2⟩
  · apply Finset.card_le_card_of_injOn (fun v => rail (v, value v))
    · intro v hv
      apply within
      by_cases positive : original v ∈ selected
      · simp [value, positive, rail]
      · have negative := ((Finset.mem_filter.mp hv).2).resolve_left positive
        simpa [value, positive, rail] using negative
    · intro v _ w _ eq
      exact congrArg Prod.fst (rail_inj eq)

/-- A feasible component of a saturated formula must be large enough to
    contain a choice for every occurring variable. -/
theorem saturated_feasible_marks_lower (f : CNF Nat) (allowed : Finset Nat)
    (inside : allowed ⊆ allMarks (saturate f)) (works : Feasible (saturate f) allowed) :
    (saturate f).vars.toFinset.card ≤ allowed.card := by
  obtain ⟨used, value, subset, nonempty, safe, bound⟩ := mark_witness_card _ _ inside works
  rwa [saturate_autarky_total f (a := value) subset nonempty safe] at bound

theorem sat_initial_component_large (f : CNF Nat) (sat : f ∈ ThreeSAT) :
    let g := saturateThreeSAT f
    ∃ c ∈ liveComponents g (prepare g (allMarks g)), g.vars.toFinset.card ≤ c.card := by
  let g := saturateThreeSAT f
  let root := prepare g (allMarks g)
  have feasible : Feasible g (allMarks g) :=
    (feasible_iff_autarky g).mpr ((saturateThreeSAT_correct f).mpr sat).2
  obtain ⟨c, inside, works⟩ := (feasible_liveComponents g root).mp ((prepare_sound g _).mpr feasible)
  exact ⟨c, inside, saturated_feasible_marks_lower _ c
    ((liveComponents_subset inside).trans (prepare_subset g _)) works⟩

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.bufferedFamily_one_component
#print axioms AutarkyConflictSearch.bufferedFamily_componentStep
#print axioms AutarkyConflictSearch.bufferedFamily_componentExpansions_lower
#print axioms AutarkyConflictSearch.sat_initial_component_large
