import AutarkyProjectionSearch

/-! Consistency-aware checks for the same witness projection. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

theorem probeRound_fixed_of_consistent {f : CNF Nat} {selected : Finset Nat}
    (safe : Autarky (relaxedAutarky f) selected (fun _ => true)) (consistent : Consistent f selected) :
    (probeRound f selected).1 = selected := by
  apply fixed_of_supported f _
    (Finset.Subset.antisymm (close_subset _ _) (close_greatest safe (Finset.Subset.refl _)))
  intro v live _
  have h := mem_conflicts.mp live
  exact (consistent v h.1 h.2).elim

theorem prepare_keeps_consistent {f : CNF Nat} {selected allowed : Finset Nat}
    (safe : Autarky (relaxedAutarky f) selected (fun _ => true)) (consistent : Consistent f selected)
    (sub : selected ⊆ allowed) : selected ⊆ prepare f allowed :=
  prepare_greatest f (probeRound_fixed_of_consistent safe consistent) sub

def noRetainedTrigger (target residual : Finset Nat) (c : Clause Nat) : Bool :=
  c.all fun l =>
    decide (rail (l.1, true) ∈ target → rail (l.1, true) ∉ residual) &&
    decide (rail (l.1, false) ∈ target → rail (l.1, false) ∉ residual)

def preparedProjectionRow (f : CNF Nat) (source target : Finset Nat) (c : Clause Nat) : Bool :=
  noRetainedTrigger target (prepare f (source \ retainedHeads c target)) c

def preparedProjectionCheck (f : CNF Nat) (source target : Finset Nat) : Bool :=
  decide (prepare f (source \ target) = ∅) && f.all (preparedProjectionRow f source target)

theorem preparedProjectionRow_iff (f : CNF Nat) (source target : Finset Nat) (c : Clause Nat) :
    preparedProjectionRow f source target c = true ↔
      ∀ l ∈ c, ∀ s : Bool, rail (l.1, s) ∈ target →
        rail (l.1, s) ∉ prepare f (source \ retainedHeads c target) := by
  simp only [preparedProjectionRow, noRetainedTrigger, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro check l hl s
    cases s
    · exact (check l hl).2
    · exact (check l hl).1
  · intro check l hl
    exact ⟨check l hl true, check l hl false⟩

theorem preparedProjectionCheck_conditions (f : CNF Nat) (source target : Finset Nat) :
    preparedProjectionCheck f source target = true ↔
      prepare f (source \ target) = ∅ ∧
      ∀ c ∈ f, ∀ l ∈ c, ∀ s : Bool, rail (l.1, s) ∈ target →
        rail (l.1, s) ∉ prepare f (source \ retainedHeads c target) := by
  simp [preparedProjectionCheck, List.all_eq_true, preparedProjectionRow_iff]

theorem preparedProjectionCheck_maps_fixed {f : CNF Nat} {source target selected : Finset Nat}
    (check : preparedProjectionCheck f source target = true)
    (sub : selected ⊆ source) (used : selected.Nonempty)
    (fixed : (probeRound f selected).1 = selected) :
    (selected ∩ target).Nonempty ∧ Autarky (relaxedAutarky f) (selected ∩ target) (fun _ => true) := by
  simp only [preparedProjectionCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at check
  rcases check with ⟨nonemptyCheck, rows⟩
  constructor
  · by_contra empty
    have avoids : selected ⊆ source \ target := fun p hp =>
      Finset.mem_sdiff.mpr ⟨sub hp, fun ht => empty ⟨p, Finset.mem_inter.mpr ⟨hp, ht⟩⟩⟩
    have survives := prepare_greatest f fixed avoids
    rw [nonemptyCheck] at survives
    obtain ⟨p, hp⟩ := used
    exact Finset.notMem_empty p (survives hp)
  · apply (relaxed_safe_iff f _).mpr
    intro c hc l hl s hit
    by_contra missing
    have avoids : selected ⊆ source \ retainedHeads c target := by
      intro p hp
      refine Finset.mem_sdiff.mpr ⟨sub hp, ?_⟩
      intro head
      obtain ⟨inside, w, hw, rfl⟩ := mem_retainedHeads.mp head
      exact missing ⟨w, hw, Finset.mem_inter.mpr ⟨hp, inside⟩⟩
    obtain ⟨inSelected, inTarget⟩ := Finset.mem_inter.mp hit
    exact (preparedProjectionRow_iff f source target c).mp (rows c hc) l hl s inTarget
      (prepare_greatest f fixed avoids inSelected)

theorem preparedProjectionCheck_maps {f : CNF Nat} {source target selected : Finset Nat}
    (check : preparedProjectionCheck f source target = true)
    (sub : selected ⊆ source) (used : selected.Nonempty)
    (safe : Autarky (relaxedAutarky f) selected (fun _ => true)) (consistent : Consistent f selected) :
    (selected ∩ target).Nonempty ∧ Autarky (relaxedAutarky f) (selected ∩ target) (fun _ => true) :=
  preparedProjectionCheck_maps_fixed check sub used (probeRound_fixed_of_consistent safe consistent)

theorem preparedProjectionCheck_feasible {f : CNF Nat} {source target : Finset Nat}
    (check : preparedProjectionCheck f source target = true) (hasSource : Feasible f source) :
    Feasible f target := by
  obtain ⟨selected, below, used, safe, consistent⟩ := hasSource
  obtain ⟨hasProjected, safeProjected⟩ := preparedProjectionCheck_maps check below used safe consistent
  exact ⟨selected ∩ target, Finset.inter_subset_right, hasProjected, safeProjected, fun v hv both =>
    consistent v hv ⟨(Finset.mem_inter.mp both.1).1, (Finset.mem_inter.mp both.2).1⟩⟩

theorem prepare_subset_close (f : CNF Nat) (allowed : Finset Nat) : prepare f allowed ⊆ close f allowed := by
  let ready := prepare f allowed
  have stable : (probeRound f ready).1 = ready := prepare_fixed f allowed
  have sub : (probeRound f ready).1 ⊆ close f ready := by
    unfold probeRound
    exact (close_subset f _).trans Finset.sdiff_subset
  rw [stable] at sub
  exact sub.trans (close_mono (prepare_subset f allowed))

theorem projectionCheck_implies_prepared {f : CNF Nat} {source target : Finset Nat}
    (check : projectionCheck f source target = true) : preparedProjectionCheck f source target = true := by
  obtain ⟨noEmpty, rows⟩ := (projectionCheck_conditions f source target).mp check
  simp only [preparedProjectionCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · have below := prepare_subset_close f (source \ target)
    rw [noEmpty] at below
    exact Finset.Subset.antisymm below (Finset.empty_subset _)
  · intro c hc
    apply (preparedProjectionRow_iff f source target c).mpr
    intro l hl s inTarget hit
    exact (projectionRow_iff f source target c).mp (rows c hc) l hl s inTarget
      (prepare_subset_close f _ hit)

private def runPreparation (f : CNF Nat) (allowed : Finset Nat) : Finset Nat × Nat :=
  runProbes f (allowed.card + 1) allowed

private def preparedRowsCharged (f : CNF Nat) (source target : Finset Nat) :
    CNF Nat → Bool × Nat
  | [] => (true, 0)
  | c :: rest =>
    let ready := runPreparation f (source \ retainedHeads c target)
    if noRetainedTrigger target ready.1 c then
      let tail := preparedRowsCharged f source target rest
      (tail.1, ready.2 + tail.2)
    else (false, ready.2)

private theorem preparedRowsCharged_answer (f : CNF Nat) (source target : Finset Nat) (rows : CNF Nat) :
    (preparedRowsCharged f source target rows).1 = rows.all (preparedProjectionRow f source target) := by
  induction rows with
  | nil => rfl
  | cons c rest ih =>
    change (if preparedProjectionRow f source target c then
      ((preparedRowsCharged f source target rest).1,
        (runPreparation f (source \ retainedHeads c target)).2 + (preparedRowsCharged f source target rest).2)
      else (false, (runPreparation f (source \ retainedHeads c target)).2)).1 = _
    cases h : preparedProjectionRow f source target c <;> simp [h, List.all_cons, ih]

theorem prepareBudget_le (f : CNF Nat) {inside outside : Finset Nat} (sub : inside ⊆ outside) :
    prepareBudget f inside ≤ prepareBudget f outside := by
  have count := Finset.card_le_card (conflicts_mono f sub)
  exact Nat.mul_le_mul (Nat.add_le_add_right (Finset.card_le_card sub) 1) (by omega)

private theorem boundedPreparation (f : CNF Nat) {inside outside : Finset Nat} (sub : inside ⊆ outside) :
    (runPreparation f inside).2 ≤ prepareBudget f outside :=
  (runProbes_charge f _ inside).trans (prepareBudget_le f sub)

private theorem preparedRowsCharged_bound (f : CNF Nat) (source target : Finset Nat) (rows : CNF Nat) :
    (preparedRowsCharged f source target rows).2 ≤ rows.length * prepareBudget f source := by
  induction rows with
  | nil => simp [preparedRowsCharged]
  | cons c rest ih =>
    let ready := runPreparation f (source \ retainedHeads c target)
    have here : ready.2 ≤ prepareBudget f source := boundedPreparation f Finset.sdiff_subset
    change (if noRetainedTrigger target ready.1 c then
      ((preparedRowsCharged f source target rest).1, ready.2 + (preparedRowsCharged f source target rest).2)
      else (false, ready.2)).2 ≤ _
    rw [List.length_cons, Nat.succ_mul]
    by_cases yes : noRetainedTrigger target ready.1 c = true
    · simp only [yes, ite_true]
      omega
    · simp only [yes, Bool.false_eq_true, ite_false]
      omega

/-- Account for the closures of every preparation reached by the check. -/
def chargedPreparedProjection (f : CNF Nat) : ChargedProjection := fun source target =>
  let ready := runPreparation f (source \ target)
  if ready.1 = ∅ then
    let rows := preparedRowsCharged f source target f
    (rows.1, ready.2 + rows.2)
  else (false, ready.2)

theorem chargedPreparedProjection_answer (f : CNF Nat) (source target : Finset Nat) :
    (chargedPreparedProjection f source target).1 = preparedProjectionCheck f source target := by
  have eq : (runPreparation f (source \ target)).1 = prepare f (source \ target) := rfl
  by_cases empty : prepare f (source \ target) = ∅
  · simp [chargedPreparedProjection, preparedProjectionCheck, eq, empty, preparedRowsCharged_answer]
  · simp [chargedPreparedProjection, preparedProjectionCheck, eq, empty]

theorem chargedPreparedProjection_bound (f : CNF Nat) (source target : Finset Nat) :
    (chargedPreparedProjection f source target).2 ≤ projectionAllowance f * prepareBudget f source := by
  let ready := runPreparation f (source \ target)
  have here : ready.2 ≤ prepareBudget f source := boundedPreparation f Finset.sdiff_subset
  have rows := preparedRowsCharged_bound f source target f
  change (if ready.1 = ∅ then ((preparedRowsCharged f source target f).1,
    ready.2 + (preparedRowsCharged f source target f).2) else (false, ready.2)).2 ≤ _
  rw [projectionAllowance, Nat.succ_mul]
  by_cases empty : ready.1 = ∅
  · simp only [empty, ite_true]
    omega
  · simp only [empty, ite_false]
    omega

private theorem chargedPreparedProjection_sound {f : CNF Nat} {source target : Finset Nat}
    (accept : (chargedPreparedProjection f source target).1 = true) : Feasible f source → Feasible f target :=
  preparedProjectionCheck_feasible ((chargedPreparedProjection_answer f source target).symm ▸ accept)

abbrev preparedProjectionStep (f : CNF Nat) := projectionStepWith f (chargedPreparedProjection f)
abbrev preparedProjectionStepCharged (f : CNF Nat) := projectionStepWithCharged f (chargedPreparedProjection f)

theorem preparedProjectionExplore_correct (f : CNF Nat) (eligible : Finset Nat) :
    ∃ answer, explore (preparedProjectionStep f) (2 ^ eligible.card) [] [eligible] = some answer ∧
      (answer = true ↔ Feasible f eligible) :=
  projectionExploreWith_correct f _ (@chargedPreparedProjection_sound f) eligible

theorem preparedProjectionStep_charge (f : CNF Nat) (eligible : Finset Nat) :
    (preparedProjectionStepCharged f eligible).2 ≤ 2 * (projectionAllowance f * prepareBudget f eligible) := by
  apply projectionStepWith_charge
  intro a ha b _
  exact (chargedPreparedProjection_bound f a b).trans
    (Nat.mul_le_mul_left _ (prepareBudget_le f ha))

def preparedProjectionThreeSAT (f : CNF Nat) : Bool :=
  let g := saturateThreeSAT f
  projectionAutarkyWith g (chargedPreparedProjection g)

theorem preparedProjectionThreeSAT_correct (f : CNF Nat) : preparedProjectionThreeSAT f = true ↔ f ∈ ThreeSAT := by
  let g := saturateThreeSAT f
  change projectionAutarkyWith g (chargedPreparedProjection g) = true ↔ f ∈ ThreeSAT
  rw [projectionAutarkyWith_correct g _ (@chargedPreparedProjection_sound g), ← saturateThreeSAT_correct f]
  have width : ∀ c ∈ g, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  exact (and_iff_right width).symm

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.preparedProjectionCheck_maps_fixed
#print axioms AutarkyConflictSearch.preparedProjectionCheck_maps
#print axioms AutarkyConflictSearch.preparedProjectionCheck_feasible
#print axioms AutarkyConflictSearch.projectionCheck_implies_prepared
#print axioms AutarkyConflictSearch.preparedProjectionStep_charge
#print axioms AutarkyConflictSearch.preparedProjectionThreeSAT_correct
