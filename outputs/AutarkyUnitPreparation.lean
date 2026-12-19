import AutarkyUnitClosure

/-! Read matched domains, propagate forced literals, and lift the surviving domains. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

def sourceLiterals (f : CNF Nat) : Finset (Literal Nat) :=
  f.vars.toFinset.biUnion fun v => {(v, true), (v, false)}

theorem mem_sourceLiterals (f : CNF Nat) (l : Literal Nat) :
    l ∈ sourceLiterals f ↔ l.1 ∈ f.vars := by
  rcases l with ⟨v, s⟩
  simp only [sourceLiterals, mem_biUnion, List.mem_toFinset, mem_insert, mem_singleton]
  constructor
  · rintro ⟨w, hw, same | same⟩
    · exact (Prod.mk.inj same).1.symm ▸ hw
    · exact (Prod.mk.inj same).1.symm ▸ hw
  · intro hv
    exact ⟨v, hv, by cases s <;> simp⟩

def centerOptions (allowed : Finset Nat) : Finset Bool :=
  Finset.univ.filter fun s => rail (0, s) ∈ allowed ∧ rail (1, !s) ∈ allowed

theorem mem_centerOptions {allowed : Finset Nat} {s : Bool} :
    s ∈ centerOptions allowed ↔ rail (0, s) ∈ allowed ∧ rail (1, !s) ∈ allowed := by
  simp [centerOptions]

def sourceSeed (f : CNF Nat) (allowed : Finset Nat) : Finset (Literal Nat) :=
  (sourceLiterals f).filter fun l => sourceRail (opposite l) ∉ allowed ∨ mateRail (opposite l) ∉ allowed

theorem mem_sourceSeed {f : CNF Nat} {allowed : Finset Nat} {l : Literal Nat} :
    l ∈ sourceSeed f allowed ↔
      l.1 ∈ f.vars ∧ (sourceRail (opposite l) ∉ allowed ∨ mateRail (opposite l) ∉ allowed) := by
  simp [sourceSeed, mem_sourceLiterals]

private theorem sourceSeed_antitone (f : CNF Nat) {a b : Finset Nat} (sub : a ⊆ b) :
    sourceSeed f b ⊆ sourceSeed f a := by
  intro l hin
  obtain ⟨occurs, missing⟩ := mem_sourceSeed.mp hin
  exact mem_sourceSeed.mpr ⟨occurs, missing.elim (fun h => Or.inl fun x => h (sub x))
    (fun h => Or.inr fun x => h (sub x))⟩

def liftDomains (f : CNF Nat) (centers : Finset Bool) (facts : Finset (Literal Nat)) : Finset Nat :=
  (centers.biUnion fun s => {rail (0, s), rail (1, !s)}) ∪
  (((sourceLiterals f).filter fun l => opposite l ∉ facts).biUnion fun l => {sourceRail l, mateRail l})

private theorem mem_liftDomains (f : CNF Nat) (centers : Finset Bool) (facts : Finset (Literal Nat)) (p : Nat) :
    p ∈ liftDomains f centers facts ↔
      (∃ s ∈ centers, p = rail (0, s) ∨ p = rail (1, !s)) ∨
      ∃ l, l.1 ∈ f.vars ∧ opposite l ∉ facts ∧ (p = sourceRail l ∨ p = mateRail l) := by
  simp [liftDomains, mem_biUnion, mem_sourceLiterals, and_assoc]

theorem source_mem_lift (f : CNF Nat) (centers : Finset Bool) (facts : Finset (Literal Nat)) (l : Literal Nat) :
    sourceRail l ∈ liftDomains f centers facts ↔ l.1 ∈ f.vars ∧ opposite l ∉ facts := by
  rw [mem_liftDomains]
  constructor
  · rintro (⟨s, _, eq | eq⟩ | ⟨r, occurs, supported, eq | eq⟩)
    · exact (center_source_ne 0 s l (by decide) eq.symm).elim
    · exact (center_source_ne 1 (!s) l (by decide) eq.symm).elim
    · rw [sourceRail_injective eq]
      exact ⟨occurs, supported⟩
    · exact (rails_source_mate_ne l r eq).elim
  · exact fun ⟨occurs, notForced⟩ => Or.inr ⟨l, occurs, notForced, Or.inl rfl⟩

theorem mate_mem_lift (f : CNF Nat) (centers : Finset Bool) (facts : Finset (Literal Nat)) (l : Literal Nat) :
    mateRail l ∈ liftDomains f centers facts ↔ l.1 ∈ f.vars ∧ opposite l ∉ facts := by
  rw [mem_liftDomains]
  constructor
  · rintro (⟨s, _, eq | eq⟩ | ⟨r, occurs, supported, eq | eq⟩)
    · exact (center_mate_ne 0 s l (by decide) eq.symm).elim
    · exact (center_mate_ne 1 (!s) l (by decide) eq.symm).elim
    · exact (rails_source_mate_ne r l eq.symm).elim
    · rw [mateRail_injective eq]
      exact ⟨occurs, supported⟩
  · exact fun ⟨occurs, notForced⟩ => Or.inr ⟨l, occurs, notForced, Or.inr rfl⟩

private theorem center_mem_lift_iff (f : CNF Nat) (centers : Finset Bool) (facts : Finset (Literal Nat))
    (s : Bool) :
    (rail (0, s) ∈ liftDomains f centers facts ↔ s ∈ centers) ∧
      (rail (1, !s) ∈ liftDomains f centers facts ↔ s ∈ centers) := by
  rw [mem_liftDomains, mem_liftDomains]
  constructor <;> constructor
  · rintro (⟨t, ht, same | same⟩ | ⟨l, _, _, same | same⟩)
    · exact (Prod.mk.inj (rail_injective same)).2.symm ▸ ht
    · exact False.elim ((by decide : (0 : Nat) ≠ 1) (Prod.mk.inj (rail_injective same)).1)
    · exact (center_source_ne 0 s l (by decide) same).elim
    · exact (center_mate_ne 0 s l (by decide) same).elim
  · exact fun hs => Or.inl ⟨s, hs, Or.inl rfl⟩
  · rintro (⟨t, ht, same | same⟩ | ⟨l, _, _, same | same⟩)
    · exact False.elim ((by decide : (1 : Nat) ≠ 0) (Prod.mk.inj (rail_injective same)).1)
    · have eq := (Prod.mk.inj (rail_injective same)).2
      have st : s = t := by cases s <;> cases t <;> simp_all
      exact st.symm ▸ ht
    · exact (center_source_ne 1 (!s) l (by decide) same).elim
    · exact (center_mate_ne 1 (!s) l (by decide) same).elim
  · exact fun hs => Or.inl ⟨s, hs, Or.inr rfl⟩

private theorem rule_body_iff (c : Clause Nat) (l : Literal Nat) (facts : Finset (Literal Nat)) :
    (PropagationRepair.rule c l).body ⊆ facts ↔
      ∀ w ∈ c, w ≠ l → opposite w ∈ facts := by
  constructor
  · intro hasBody w hw unequal
    apply hasBody
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr unequal⟩, rfl⟩)
  · intro gives q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨member, different⟩ := List.mem_filter.mp hw
    exact gives w member (bne_iff_ne.mp different)

private theorem seed_closed (f : CNF Nat) {marks : Finset Nat}
    (paired : SourcePaired f marks) (unit : UnitClosed f marks) :
    ForwardKnowledge.Closed (PropagationRepair.compile f) (sourceSeed f marks) := by
  apply Finset.Subset.antisymm _ (ForwardKnowledge.seed_step _ _)
  intro l computed
  rcases ForwardKnowledge.mem_step.mp computed with old | ⟨r, hr, known, same⟩
  · exact old
  · obtain ⟨c, hc, inside⟩ := List.mem_flatMap.mp hr
    obtain ⟨head, member, rfl⟩ := List.mem_map.mp inside
    change head = l at same
    subst l
    have v : head.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c, hc, head.2, by simpa using member⟩
    apply mem_sourceSeed.mpr
    refine ⟨v, Or.inl (unit c hc head member ?_)⟩
    intro w hw different hit
    have wUsed : w.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c, hc, w.2, by simpa using hw⟩
    have forcedOpposite := (rule_body_iff c head _).mp known w hw different
    obtain ⟨_, absent⟩ := mem_sourceSeed.mp forcedOpposite
    rw [opposite_opposite] at absent
    exact absent.elim (fun no => no hit) (fun no => no (paired w.1 wUsed w.2 |>.mp hit))

private theorem seed_no_opposite {f : CNF Nat} {marks : Finset Nat} {l : Literal Nat}
    (a : sourceRail l ∈ marks) (b : mateRail l ∈ marks) : opposite l ∉ sourceSeed f marks := by
  intro member
  rcases (mem_sourceSeed.mp member).2 with h | h
  · exact h (by simpa using a)
  · exact h (by simpa using b)

private theorem seed_consistent (f : CNF Nat) {marks : Finset Nat}
    (available : SourceAvailable f marks) :
    PropagationRepair.conflict (sourceSeed f marks) = false := by
  simp only [PropagationRepair.conflict, decide_eq_false_iff_not]
  rintro ⟨⟨v, t⟩, left, right⟩
  obtain ⟨s, yes, mate⟩ := available v (mem_sourceSeed.mp left).1
  have excludes := seed_no_opposite (f := f) yes mate
  cases s <;> cases t
  · exact excludes right
  · exact excludes left
  · exact excludes left
  · exact excludes right

private theorem lifted_fixed (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    {centers : Finset Bool} (center : centers.Nonempty) {facts : Finset (Literal Nat)}
    (closed : ForwardKnowledge.Closed (PropagationRepair.compile f) facts)
    (consistent : PropagationRepair.conflict facts = false) :
    (probeRound (saturate f) (liftDomains f centers facts)).1 = liftDomains f centers facts := by
  apply probeFixed_of_unitClosed f rows
  · intro s
    obtain ⟨left, right⟩ := center_mem_lift_iff f centers facts s
    exact left.trans right.symm
  · intro v _ s
    exact (source_mem_lift f centers facts (v, s)).trans (mate_mem_lift _ _ _ _).symm
  · obtain ⟨s, hs⟩ := center
    exact ⟨s, (center_mem_lift_iff f centers facts s).1.mpr hs, (center_mem_lift_iff f centers facts s).2.mpr hs⟩
  · intro v occurs
    have noBoth : ¬ ∃ l ∈ facts, opposite l ∈ facts := of_decide_eq_false consistent
    by_cases fixed : (v, false) ∈ facts
    · have free : opposite (v, false) ∉ facts := fun h => noBoth ⟨(v, false), fixed, h⟩
      exact ⟨false, (source_mem_lift f centers facts _).mpr ⟨occurs, free⟩,
        (mate_mem_lift f centers facts _).mpr ⟨occurs, free⟩⟩
    · exact ⟨true, (source_mem_lift f centers facts _).mpr ⟨occurs, fixed⟩,
        (mate_mem_lift f centers facts _).mpr ⟨occurs, fixed⟩⟩
  · intro c hc l member only
    have lits {w : Literal Nat} (hw : w ∈ c) : w.1 ∈ f.vars :=
      CNF.mem_vars.mpr ⟨c, hc, w.2, by simpa using hw⟩
    have force : l ∈ facts :=
      ForwardKnowledge.derives_of_closed closed (PropagationRepair.original_rule f c l hc member)
        ((rule_body_iff c l _).mpr fun w hw different => by
          by_contra absent
          exact only w hw different ((source_mem_lift f centers facts w).mpr ⟨lits hw, absent⟩))
    intro impossible
    have no := ((source_mem_lift f centers facts (opposite l)).mp impossible).2
    exact no (by simpa using force)

def unitPrepare (f : CNF Nat) (allowed : Finset Nat) : Finset Nat :=
  let centers := centerOptions allowed
  let facts := ForwardKnowledge.close (PropagationRepair.compile f) (sourceSeed f allowed)
  if centers.Nonempty ∧ PropagationRepair.conflict facts = false then
    liftDomains f centers facts
  else ∅

private theorem lift_subset_allowed (f : CNF Nat) (allowed : Finset Nat) {centers : Finset Bool}
    (subCenter : centers ⊆ centerOptions allowed) {facts : Finset (Literal Nat)}
    (contains : sourceSeed f allowed ⊆ facts) : liftDomains f centers facts ⊆ allowed := by
  intro p hit
  rcases (mem_liftDomains f _ _ p).mp hit with ⟨s, hs, rfl | rfl⟩ | ⟨l, hl, notForced, rfl | rfl⟩
  · exact (mem_centerOptions.mp (subCenter hs)).1
  · exact (mem_centerOptions.mp (subCenter hs)).2
  · by_contra gone
    exact notForced (contains (mem_sourceSeed.mpr
      ⟨hl, Or.inl (by simpa using gone)⟩))
  · by_contra gone
    exact notForced (contains (mem_sourceSeed.mpr
      ⟨hl, Or.inr (by simpa using gone)⟩))

theorem unitPrepare_eq_prepare (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    (allowed : Finset Nat) (within : allowed ⊆ allMarks (saturate f)) :
    unitPrepare f allowed = prepare (saturate f) allowed := by
  let program := PropagationRepair.compile f
  let facts := ForwardKnowledge.close program (sourceSeed f allowed)
  let centers := centerOptions allowed
  have closure : ForwardKnowledge.Closed program facts := ForwardKnowledge.close_closed _ _
  have contains : sourceSeed f allowed ⊆ facts := ForwardKnowledge.close_contains _ _
  have front : unitPrepare f allowed ⊆ prepare (saturate f) allowed := by
    change (if centers.Nonempty ∧ PropagationRepair.conflict facts = false then
      liftDomains f centers facts else ∅) ⊆ _
    split
    · rename_i h
      exact prepare_greatest _ (lifted_fixed f rows h.1 closure h.2)
        (lift_subset_allowed f allowed (Finset.Subset.refl _) contains)
    · exact Finset.empty_subset _
  apply Finset.Subset.antisymm front
  let w := prepare (saturate f) allowed
  have below : w ⊆ allowed := prepare_subset _ _
  have live : w ⊆ allMarks (saturate f) := below.trans within
  by_cases used : w.Nonempty
  · obtain ⟨centerPair, sourcePair, centerOk, sourceOk, unit⟩ :=
      (saturated_probeFixed_iff f rows live used).mp (prepare_fixed _ _)
    have factsLeast : facts ⊆ sourceSeed f w :=
      ForwardKnowledge.close_least _ (seed_closed f sourcePair unit) (sourceSeed_antitone f below)
    have centerSeed : centers.Nonempty := by
      obtain ⟨s, a, b⟩ := centerOk
      exact ⟨s, mem_centerOptions.mpr ⟨below a, below b⟩⟩
    have consistent : PropagationRepair.conflict facts = false := by
      cases h : PropagationRepair.conflict facts
      · rfl
      · have bad := PropagationRepair.conflict_mono factsLeast h
        rw [seed_consistent f sourceOk] at bad
        contradiction
    change w ⊆ (if centers.Nonempty ∧ PropagationRepair.conflict facts = false then
      liftDomains f centers facts else ∅)
    rw [ite_eq_left ⟨centerSeed, consistent⟩]
    intro p hp
    obtain ⟨v, hl, s, rfl⟩ := mem_allMarks.mp (live hp)
    rcases saturate_name_cases f hl with rfl | rfl | ⟨v, hv, rfl | rfl⟩
    · exact (center_mem_lift_iff f centers facts s).1.mpr
        (mem_centerOptions.mpr ⟨below hp, below ((centerPair s).mp hp)⟩)
    · have hs : rail (1, !(!s)) ∈ w := by simpa using hp
      have cp := mem_centerOptions.mpr ⟨below ((centerPair (!s)).mpr hs), below hs⟩
      simpa only [Bool.not_not] using (center_mem_lift_iff f centers facts (!s)).2.mpr cp
    · have paired := (sourcePair v hv s).mp hp
      exact (source_mem_lift f centers facts (v, s)).mpr
        ⟨hv, fun h => seed_no_opposite hp paired (factsLeast h)⟩
    · have hp' : mateRail (v, !s) ∈ w := by
        change rail (complement v, !(!s)) ∈ w
        simpa only [Bool.not_not] using hp
      have paired := (sourcePair v hv (!s)).mpr hp'
      have keep := (mate_mem_lift f centers facts (v, !s)).mpr
        ⟨hv, fun h => seed_no_opposite paired hp' (factsLeast h)⟩
      change rail (complement v, !(!s)) ∈ liftDomains f centers facts at keep
      simpa only [Bool.not_not] using keep
  · have empty : w = ∅ := Finset.not_nonempty_iff_eq_empty.mp used
    change w ⊆ unitPrepare f allowed
    simp [empty]

def sourceRuleScans (f : CNF Nat) (allowed : Finset Nat) : Nat :=
  let program := PropagationRepair.compile f
  let seed := sourceSeed f allowed
  ForwardKnowledge.sweeps program (ForwardKnowledge.heads program \ seed).card seed * program.length

theorem sourceRuleScans_bound (f : CNF Nat) (allowed : Finset Nat) :
    sourceRuleScans f allowed ≤ (f.map List.length).sum ^ 2 := by
  unfold sourceRuleScans
  rw [pow_two, ← PropagationRepair.compile_length]
  exact Nat.mul_le_mul_right _ (ForwardKnowledge.close_sweeps_le_rules _ _)

theorem centerOptions_unitPrepare (f : CNF Nat) (allowed : Finset Nat)
    (live : (unitPrepare f allowed).Nonempty) :
    centerOptions (unitPrepare f allowed) = centerOptions allowed := by
  let facts := ForwardKnowledge.close (PropagationRepair.compile f) (sourceSeed f allowed)
  by_cases good : (centerOptions allowed).Nonempty ∧ PropagationRepair.conflict facts = false
  · have ready : unitPrepare f allowed = liftDomains f (centerOptions allowed) facts := ite_eq_left good
    rw [ready]
    ext s
    rw [mem_centerOptions]
    have ⟨left, right⟩ := center_mem_lift_iff f (centerOptions allowed) facts s
    change (rail (0, s) ∈ liftDomains f (centerOptions allowed) facts ∧
      rail (1, !s) ∈ liftDomains f (centerOptions allowed) facts) ↔ s ∈ centerOptions allowed
    rw [left, right, and_self]
  · have empty : unitPrepare f allowed = ∅ := ite_eq_right good
    simp [empty] at live

private theorem fixed_center_slice (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    {marks : Finset Nat} (fixed : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (phase : true ∈ centerOptions marks) :
    ∃ w : Finset Nat, (probeRound (saturate f) w).1 = w ∧ w ⊆ marks ∧
      rail (0, true) ∈ w ∧ rail (0, false) ∉ w ∧
      ∀ l : Literal Nat, l.1 ∈ f.vars → sourceRail l ∈ marks → sourceRail l ∈ w := by
  have live : marks.Nonempty := ⟨_, (mem_centerOptions.mp phase).1⟩
  obtain ⟨_, paired, _, available, unit⟩ := (saturated_probeFixed_iff f rows within live).mp fixed
  let facts := sourceSeed f marks
  let centers : Finset Bool := {true}
  let w := liftDomains f centers facts
  refine ⟨w, lifted_fixed f rows (Finset.singleton_nonempty true) (seed_closed f paired unit)
    (seed_consistent f available), lift_subset_allowed f marks ?_ (Finset.Subset.refl _), ?_, ?_, ?_⟩
  · exact Finset.singleton_subset_iff.mpr phase
  · exact (center_mem_lift_iff f centers facts true).1.mpr (Finset.mem_singleton_self _)
  · intro no
    have member := (center_mem_lift_iff f centers facts false).1.mp no
    simp [centers] at member
  · intro l occurs present
    exact (source_mem_lift f centers facts l).mpr
      ⟨occurs, seed_no_opposite present ((paired l.1 occurs l.2).mp present)⟩

theorem saturated_projection_keeps_normalized_children (f : CNF Nat) (rows : ∀ c ∈ f, c ≠ [])
    {marks : Finset Nat} (stable : (probeRound (saturate f) marks).1 = marks)
    (within : marks ⊆ allMarks (saturate f)) (center : ∀ s : Bool, rail (0, s) ∈ marks)
    {v : Nat} (used : v ∈ f.vars) (pivot : pickConflict (saturate f) marks = some (original v))
    (both : ∀ s : Bool, (prepare (saturate f) (marks.erase (rail (original v, !s)))).Nonempty) :
    preparedProjectionStep (saturate f) marks =
      .branch [prepare (saturate f) (marks.erase (rail (original v, true))),
        prepare (saturate f) (marks.erase (rail (original v, false)))] := by
  apply saturated_projection_keeps_both f stable within center used pivot
  intro s
  let g := saturate f
  let a := marks.erase (rail (original v, !s))
  let child := prepare g a
  have below : a ⊆ allMarks g := (Finset.erase_subset _ _).trans within
  have capped : child ⊆ allMarks g := (prepare_subset g a).trans below
  have centerIn : true ∈ centerOptions a := by
    apply mem_centerOptions.mpr
    change rail (0, true) ∈ a ∧ rail (1, false) ∈ a
    exact ⟨Finset.mem_erase.mpr ⟨center_source_ne 0 true (v, !s) (by decide), center true⟩,
      Finset.mem_erase.mpr ⟨center_source_ne 1 false (v, !s) (by decide),
        (saturated_center_membership f stable true).mp (center true)⟩⟩
  have allowedPhase : true ∈ centerOptions child := by
    unfold child
    rw [← unitPrepare_eq_prepare f rows a below, centerOptions_unitPrepare]
    · exact centerIn
    · rw [unitPrepare_eq_prepare f rows a below]
      exact both s
  have chosen : sourceRail (v, s) ∈ child := by
    obtain ⟨t, phase, _⟩ := sourceAvailable_of_probeFixed f (prepare_fixed g a) capped (both s) v used
    have eq : t = s := by
      have neq := (Finset.mem_erase.mp (prepare_subset g a phase)).1
      cases t <;> cases s <;> simp_all
    simpa only [eq] using phase
  obtain ⟨w, hf, hw, pos, neg, keep⟩ :=
    fixed_center_slice f rows (prepare_fixed g a) capped allowedPhase
  exact ⟨w, hf, hw.trans (prepare_subset g a), keep (v, s) used chosen, pos, neg⟩

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.unitPrepare_eq_prepare
#print axioms AutarkyConflictSearch.sourceRuleScans_bound
#print axioms AutarkyConflictSearch.saturated_projection_keeps_normalized_children
