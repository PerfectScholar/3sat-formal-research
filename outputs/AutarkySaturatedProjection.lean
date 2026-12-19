import AutarkyPreparedProjection
import AutarkyComponentLower

/-! Projection and dependency paths for the actual saturation reduction. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch Cslib.Logic.PL Finset

private theorem probe_pair_membership {f : CNF Nat} {marks : Finset Nat} {x y : Nat}
    (stable : (probeRound f marks).1 = marks) (rows : ∀ s : Bool, [(x, s), (y, s)] ∈ f)
    (s : Bool) : rail (x, s) ∈ marks ↔ rail (y, !s) ∈ marks := by
  constructor
  · intro present
    by_contra missing
    apply fixed_missing_row stable (rows (!s)) s (List.mem_cons_self ..) _ present
    intro w hw inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (Finset.mem_erase.mp inside).1 rfl
    · exact missing (Finset.mem_erase.mp inside).2
  · intro present
    by_contra missing
    have row : [(x, !(!s)), (y, !(!s))] ∈ f := by simpa using rows s
    apply fixed_missing_row stable row (!s) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ present
    intro w hw inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact missing (by simpa using (Finset.mem_erase.mp inside).2)
    · exact (Finset.mem_erase.mp inside).1 rfl

theorem saturated_pair_membership (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    {v : Nat} (used : v ∈ f.vars) (s : Bool) :
    rail (original v, s) ∈ marks ↔ rail (complement v, !s) ∈ marks :=
  probe_pair_membership stable (saturate_pair_row f used) s

theorem saturated_center_membership (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks) (s : Bool) :
    rail (0, s) ∈ marks ↔ rail (1, !s) ∈ marks :=
  probe_pair_membership stable (saturate_center_row f) s

theorem saturated_fixed_missing_center_empty (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f))
    (noCenter : ∀ s : Bool, rail (0, s) ∉ marks) : marks = ∅ := by
  have noCenterMate (s : Bool) : rail (1, s) ∉ marks := by
    intro present
    apply noCenter (!s)
    apply (saturated_center_membership f stable (!s)).mpr
    simpa using present
  have noOriginal (w : Nat) (hw : w ∈ f.vars) (s : Bool) : rail (original w, s) ∉ marks := by
    apply fixed_missing_row stable (saturate_to_center_row f hw (!s)) s (List.mem_cons_self ..)
    intro l member hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Finset.mem_erase.mp hit).1 rfl
    · exact noCenter true (Finset.mem_erase.mp hit).2
    · exact noCenterMate true (Finset.mem_erase.mp hit).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨w, occurs, s, rfl⟩ := mem_allMarks.mp (within hp)
  rcases saturate_name_cases f occurs with rfl | rfl | ⟨w, hw, rfl | rfl⟩
  · exact noCenter s hp
  · exact noCenterMate s hp
  · exact noOriginal w hw s hp
  · apply noOriginal w hw (!s)
    apply (saturated_pair_membership f stable hw (!s)).mpr
    simpa using hp

theorem saturated_fixed_missing_pair_empty (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) {v : Nat} (used : v ∈ f.vars)
    (missing : ∀ s : Bool, rail (original v, s) ∉ marks) : marks = ∅ := by
  have noMate (s : Bool) : rail (complement v, s) ∉ marks := by
    intro present
    apply missing (!s)
    apply (saturated_pair_membership f stable used (!s)).mpr
    simpa using present
  apply saturated_fixed_missing_center_empty f stable within
  intro s
  apply fixed_missing_row stable (saturate_from_center_row f used (!s)) s (List.mem_cons_self ..)
  intro w member hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Finset.mem_erase.mp hit).1 rfl
  · exact missing true (Finset.mem_erase.mp hit).2
  · exact noMate true (Finset.mem_erase.mp hit).2

/-- Once the first two bits of a complete contradictory triple are fixed,
the prepared saturated residual is empty. -/
theorem saturated_fixed_core_empty (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) {a b c : Nat} (s t : Bool)
    (rows : ∀ r : Bool, [(a, s), (b, t), (c, r)] ∈ f)
    (missingA : rail (original a, s) ∉ marks) (missingB : rail (original b, t) ∉ marks) :
    marks = ∅ := by
  have used : c ∈ f.vars := CNF.mem_vars.mpr ⟨_, rows true, true, by simp⟩
  apply saturated_fixed_missing_pair_empty f stable within used
  intro r
  have row : [(original a, s), (original b, t), (original c, !r)] ∈ saturate f :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, rows (!r), rfl⟩))
  apply fixed_missing_row stable row r (by simp)
  intro l member hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact missingA (Finset.mem_erase.mp hit).2
  · exact missingB (Finset.mem_erase.mp hit).2
  · exact (Finset.mem_erase.mp hit).1 rfl

/-- A feasible sibling cannot give up its selected phase by intersection.
This statement does not require any particular center signs in the target. -/
theorem saturated_projection_cannot_prune_feasible (f : CNF Nat) {source target : Finset Nat}
    (within : source ⊆ allMarks (saturate f)) {v : Nat} (used : v ∈ f.vars) (s : Bool)
    (sourceMissing : rail (original v, !s) ∉ source)
    (targetMissing : rail (original v, s) ∉ target) (feasible : Feasible (saturate f) source) :
    preparedProjectionCheck (saturate f) source target = false := by
  cases check : preparedProjectionCheck (saturate f) source target with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨w, sub, nonempty, safe, consistent⟩ := feasible
    obtain ⟨usedProjection, safeProjection⟩ :=
      preparedProjectionCheck_maps check sub nonempty safe consistent
    have consistentProjection : Consistent (saturate f) (w ∩ target) := fun name occurs ⟨a, b⟩ =>
      consistent name occurs ⟨(Finset.mem_inter.mp a).1, (Finset.mem_inter.mp b).1⟩
    have empty := saturated_fixed_missing_pair_empty f
      (probeRound_fixed_of_consistent safeProjection consistentProjection)
      (Finset.inter_subset_left.trans (sub.trans within)) used (fun t => by
        intro retained
        obtain ⟨inW, inTarget⟩ := Finset.mem_inter.mp retained
        cases s <;> cases t
        · exact targetMissing inTarget
        · exact sourceMissing (sub inW)
        · exact sourceMissing (sub inW)
        · exact targetMissing inTarget)
    exact (Finset.not_nonempty_iff_eq_empty.mpr empty) usedProjection

/-- A fixed probe state can obstruct projection even when it is inconsistent.
If the sibling loses a selected phase of a source variable, its paired
phase disappears too. A common center sign then demands a missing head. -/
theorem saturated_projection_false (f : CNF Nat) {source target witness : Finset Nat}
    {v : Nat} (used : v ∈ f.vars) (s t : Bool)
    (targetFixed : (probeRound (saturate f) target).1 = target)
    (witnessFixed : (probeRound (saturate f) witness).1 = witness)
    (within : witness ⊆ source)
    (centerInWitness : rail (0, t) ∈ witness) (centerInTarget : rail (0, t) ∈ target)
    (centerOppositeMissing : rail (0, !t) ∉ witness)
    (phaseInWitness : rail (original v, s) ∈ witness)
    (phaseMissing : rail (original v, s) ∉ target)
    (oppositeMissing : rail (original v, !s) ∉ witness) :
    preparedProjectionCheck (saturate f) source target = false := by
  have mateMissing : rail (complement v, !s) ∉ target :=
    fun present => phaseMissing ((saturated_pair_membership f targetFixed used s).mpr present)
  have mateOppositeMissing : rail (complement v, s) ∉ witness := by
    intro present
    apply oppositeMissing
    apply (saturated_pair_membership f witnessFixed used (!s)).mpr
    simpa using present
  cases check : preparedProjectionCheck (saturate f) source target with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, safe⟩ := preparedProjectionCheck_maps_fixed check within
      ⟨_, centerInWitness⟩ witnessFixed
    let row : Clause Nat := [(0, !t), (original v, true), (complement v, true)]
    obtain ⟨head, member, hit⟩ := (relaxed_safe_iff _ _).mp safe row
      (saturate_from_center_row f used (!t)) (0, !t) (List.mem_cons_self ..) t
      (Finset.mem_inter.mpr ⟨centerInWitness, centerInTarget⟩)
    change head ∈ [(0, !t), (original v, true), (complement v, true)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact centerOppositeMissing (Finset.mem_inter.mp hit).1
    · cases s
      · exact oppositeMissing (Finset.mem_inter.mp hit).1
      · exact phaseMissing (Finset.mem_inter.mp hit).2
    · cases s
      · exact mateMissing (Finset.mem_inter.mp hit).2
      · exact mateOppositeMissing (Finset.mem_inter.mp hit).1

private theorem pair_path {f : CNF Nat} {marks : Finset Nat} {x y : Nat}
    (different : x ≠ y) (rows : ∀ s : Bool, [(x, s), (y, s)] ∈ f)
    (s : Bool) (left : rail (x, s) ∈ marks) (right : rail (y, !s) ∈ marks) :
    DependencyPath f marks (rail (x, s)) (rail (y, !s)) ∧
      DependencyPath f marks (rail (y, !s)) (rail (x, s)) := by
  constructor
  · apply dependencyPath_edge left right
    apply edge_from_row (rows (!s)) (List.mem_cons_self ..) (by simp)
    cases s <;> simp [different]
  · apply dependencyPath_edge right left
    have row : [(x, !(!s)), (y, !(!s))] ∈ f := by simpa using rows s
    apply edge_from_row row (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp)
    cases s <;> simp [Ne.symm different]

private theorem same_name_path {f : CNF Nat} {marks : Finset Nat} {x y : Nat}
    (different : x ≠ y) (rows : ∀ s : Bool, [(x, s), (y, s)] ∈ f)
    (s : Bool) (left : rail (x, s) ∈ marks) (right : rail (x, !s) ∈ marks) :
    DependencyPath f marks (rail (x, s)) (rail (x, !s)) := by
  apply dependencyPath_edge left right
  apply edge_from_row (rows (!s)) (List.mem_cons_self ..) (List.mem_cons_self ..)
  cases s <;> simp [different]

theorem saturated_one_component (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (nonempty : marks.Nonempty) :
    liveComponents (saturate f) marks = {marks} := by
  let g := saturate f
  have center : ∃ s : Bool, rail (0, s) ∈ marks := by
    by_contra missing
    have noPhase (s : Bool) : rail (0, s) ∉ marks := fun present => missing ⟨s, present⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (saturated_fixed_missing_center_empty f stable within noPhase)) nonempty
  obtain ⟨t, start⟩ := center
  let root := rail (0, t)
  have hubMate (s : Bool) (present : rail (0, s) ∈ marks) : rail (1, !s) ∈ marks :=
    (saturated_center_membership f stable s).mp present
  have hubPaths (s : Bool) (present : rail (0, s) ∈ marks) : DependencyPath g marks root (rail (0, s)) ∧
      DependencyPath g marks (rail (0, s)) root := by
    by_cases same : s = t
    · subst s
      exact ⟨.refl, .refl⟩
    · have opposite : s = !t := by cases s <;> cases t <;> simp_all
      subst s
      have path := same_name_path (by decide : (0 : Nat) ≠ 1) (saturate_center_row f) t start present
      have back := same_name_path (by decide : (0 : Nat) ≠ 1) (saturate_center_row f) (!t) present
        (by simpa using start)
      exact ⟨path, by simpa using back⟩
  have paired (v : Nat) (hv : v ∈ f.vars) (s : Bool)
      (a : rail (original v, s) ∈ marks) (b : rail (complement v, !s) ∈ marks) :
      DependencyPath g marks (rail (original v, s)) (rail (complement v, !s)) ∧
        DependencyPath g marks (rail (complement v, !s)) (rail (original v, s)) :=
    pair_path (by unfold original complement; omega) (saturate_pair_row f hv) s a b
  have paths (v : Nat) (hv : v ∈ f.vars) (s : Bool) (a : rail (original v, s) ∈ marks) :
      DependencyPath g marks root (rail (original v, s)) ∧
        DependencyPath g marks (rail (original v, s)) root := by
    have b := (saturated_pair_membership f stable hv s).mp a
    have back : DependencyPath g marks (rail (original v, s)) root := by
      have into (w : Nat) (present : rail (w, true) ∈ marks) (hw : w = 0 ∨ w = 1) :
          DependencyPath g marks (rail (original v, s)) (rail (w, true)) := by
        apply dependencyPath_edge a present
        apply edge_from_row (saturate_to_center_row f hv (!s)) (List.mem_cons_self ..)
          (by rcases hw with rfl | rfl <;> simp)
        cases s <;> simp [original]
      cases t
      · have mate := hubMate false start
        exact (into 1 mate (Or.inr rfl)).trans
          (pair_path (by decide : (0 : Nat) ≠ 1) (saturate_center_row f) false start mate).2
      · exact into 0 start (Or.inl rfl)
    refine ⟨?_, back⟩
    cases s
    · have toMate : DependencyPath g marks root (rail (complement v, true)) := by
        apply dependencyPath_edge start b
        apply edge_from_row (saturate_from_center_row f hv (!t)) (List.mem_cons_self ..) (by simp)
        cases t <;> simp [original, complement]
      exact toMate.trans (paired v hv false a b).2
    · apply dependencyPath_edge start a
      apply edge_from_row (saturate_from_center_row f hv (!t)) (List.mem_cons_self ..) (by simp)
      cases t <;> simp [original, complement]
  have keeps (p : Nat) (hp : p ∈ marks) : p ∈ liveComponent g marks root := by
    apply (mem_liveComponent start).mpr
    refine ⟨hp, ?_⟩
    obtain ⟨v, used, s, rfl⟩ := mem_allMarks.mp (within hp)
    rcases saturate_name_cases f used with rfl | rfl | ⟨v, hv, rfl | rfl⟩
    · exact hubPaths s hp
    · have h : rail (1, !(!s)) ∈ marks := by simpa using hp
      have other := (saturated_center_membership f stable (!s)).mpr h
      have p := pair_path (by decide : (0 : Nat) ≠ 1) (saturate_center_row f) (!s) other h
      have forward := (hubPaths (!s) other).1.trans p.1
      have backward := p.2.trans (hubPaths (!s) other).2
      simpa only [Bool.not_not] using
        And.intro forward backward
    · exact paths v hv s hp
    · have b : rail (complement v, !(!s)) ∈ marks := by simpa using hp
      have a := (saturated_pair_membership f stable hv (!s)).mpr b
      have p := paired v hv (!s) a b
      have forward := (paths v hv (!s) a).1.trans p.1
      have backward := p.2.trans (paths v hv (!s) a).2
      simpa only [Bool.not_not] using
        And.intro forward backward
  have whole : liveComponent g marks root = marks :=
    Finset.Subset.antisymm (liveComponent_subset start) keeps
  ext c
  constructor
  · intro member
    obtain ⟨p, hp, same⟩ := Finset.mem_image.mp member
    exact Finset.mem_singleton.mpr (same.symm.trans ((liveComponent_eq_of_mem start (keeps p hp)).trans whole))
  · intro member
    have same := Finset.mem_singleton.mp member
    exact Finset.mem_image.mpr ⟨root, start, whole.trans same.symm⟩

theorem prepare_close (f : CNF Nat) (marks : Finset Nat) :
    prepare f (close f marks) = prepare f marks := by
  apply Finset.Subset.antisymm (prepare_mono f (close_subset f marks))
  exact prepare_greatest f (prepare_fixed f marks) (prepare_subset_close f marks)

private theorem component_branch_of_fixed (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound f marks).1 = marks) (one : liveComponents f marks = {marks})
    (live : marks.Nonempty) {v : Nat} (pivot : pickConflict f marks = some v) :
    componentStep f marks = .branch [prepare f (marks.erase (original v)), prepare f (marks.erase (complement v))] := by
  have ready := prepare_of_fixed f marks stable
  have closed : close f marks = marks :=
    Finset.Subset.antisymm (close_subset f _) (by simpa only [ready] using prepare_subset_close f marks)
  have list := componentList_singleton_of_components one
  have raw : memoStep f marks =
      .branch [close f (marks.erase (original v)), close f (marks.erase (complement v))] := by
    simp only [memoStep, closed, live, ite_true, pivot]
  have component : componentStep f marks = probeMemoStep f marks := by
    unfold componentStep
    rw [ready, list]
    rfl
  rw [component, probeMemoStep_eq, ready, raw]
  simp only [List.map_cons, List.map_nil, prepare_close]

private theorem keep_both_of_checks (f : CNF Nat) {marks left right : Finset Nat}
    (fork : componentStep f marks = .branch [left, right])
    (first : preparedProjectionCheck f right left = false) (second : preparedProjectionCheck f left right = false) :
    preparedProjectionStep f marks = .branch [left, right] := by
  have goLeft : (chargedPreparedProjection f right left).1 = false :=
    (chargedPreparedProjection_answer f right left).trans first
  have goRight : (chargedPreparedProjection f left right).1 = false :=
    (chargedPreparedProjection_answer f left right).trans second
  change projectionStepWith f (chargedPreparedProjection f) marks = .branch [left, right]
  rw [projectionStepWith_eq, fork]
  change Action.branch (projectionPruneWith (chargedPreparedProjection f) [left, right]).1 =
    Action.branch [left, right]
  rw [projectionPruneWith_pair]
  simp only [goLeft, goRight, Bool.false_eq_true, ite_false]

theorem saturated_projection_keeps_both (f : CNF Nat) {marks : Finset Nat}
    (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (center : ∀ s : Bool, rail (0, s) ∈ marks)
    {v : Nat} (used : v ∈ f.vars) (pivot : pickConflict (saturate f) marks = some (original v))
    (localWitness : ∀ s : Bool, ∃ w : Finset Nat,
      (probeRound (saturate f) w).1 = w ∧ w ⊆ marks.erase (rail (original v, !s)) ∧
      rail (original v, s) ∈ w ∧ rail (0, true) ∈ w ∧ rail (0, false) ∉ w) :
    preparedProjectionStep (saturate f) marks =
      .branch [prepare (saturate f) (marks.erase (rail (original v, true))),
        prepare (saturate f) (marks.erase (rail (original v, false)))] := by
  let g := saturate f
  let child := fun s : Bool => prepare g (marks.erase (rail (original v, !s)))
  have childHasWitness (s : Bool) : ∃ w : Finset Nat, (probeRound g w).1 = w ∧
      w ⊆ child s ∧ rail (original v, s) ∈ w ∧ rail (original v, !s) ∉ w ∧
      rail (0, true) ∈ w ∧ rail (0, false) ∉ w := by
    obtain ⟨w, fixed, sub, phase, hub, only⟩ := localWitness s
    exact ⟨w, fixed, prepare_greatest g fixed sub, phase,
      fun h => Finset.notMem_erase _ _ (sub h), hub, only⟩
  have childCenter (s : Bool) : rail (0, true) ∈ child s := by
    obtain ⟨w, _, sub, _, _, hub, _⟩ := childHasWitness s
    exact sub hub
  have cannotProject (s : Bool) : preparedProjectionCheck g (child s) (child (!s)) = false := by
    obtain ⟨w, fixed, sub, phase, only, hub, hubOpposite⟩ := childHasWitness s
    have gone : rail (original v, s) ∉ child (!s) := by
      intro h
      have bound := prepare_subset g _ h
      exact (Finset.mem_erase.mp bound).1 (by simp)
    exact saturated_projection_false f used s true (prepare_fixed g _) fixed sub hub
      (childCenter (!s)) hubOpposite phase gone only
  have one := saturated_one_component f stable within ⟨_, center true⟩
  have fork : componentStep g marks = .branch [child false, child true] :=
    component_branch_of_fixed g stable one ⟨_, center true⟩ pivot
  exact keep_both_of_checks g fork (cannotProject true) (cannotProject false)

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.saturated_pair_membership
#print axioms AutarkyConflictSearch.saturated_fixed_core_empty
#print axioms AutarkyConflictSearch.saturated_projection_cannot_prune_feasible
#print axioms AutarkyConflictSearch.saturated_projection_false
#print axioms AutarkyConflictSearch.saturated_one_component
#print axioms AutarkyConflictSearch.saturated_projection_keeps_both
