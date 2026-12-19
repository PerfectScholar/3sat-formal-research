import AutarkyMemoSearch

/-! Batch unsupported-sign probes, with a closure-call budget. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

private def tests (f : CNF Nat) (closed : Finset Nat) : Finset (Nat × Bool) :=
  (conflicts f closed).product {true, false}

private def failed (f : CNF Nat) (closed : Finset Nat) : Finset Nat :=
  ((tests f closed).filter fun p => rail p ∉ close f (closed.erase (rail (p.1, !p.2)))).image rail

private theorem mem_failed {f : CNF Nat} {closed : Finset Nat} {p : Nat} :
    p ∈ failed f closed ↔ ∃ v ∈ conflicts f closed, ∃ s : Bool,
      p = rail (v, s) ∧ rail (v, s) ∉ close f (closed.erase (rail (v, !s))) := by
  rw [failed, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, s⟩, used, eq⟩
    obtain ⟨here, dead⟩ := Finset.mem_filter.mp used
    exact ⟨v, (Finset.mem_product.mp here).1, s, eq.symm, dead⟩
  · rintro ⟨v, here, s, rfl, dead⟩
    refine ⟨(v, s), Finset.mem_filter.mpr ⟨?_, dead⟩, rfl⟩
    exact Finset.mem_product.mpr ⟨here, by cases s <;> simp⟩

/-- The second component charges both normalizations and each sign probe. -/
def probeRound (f : CNF Nat) (eligible : Finset Nat) : Finset Nat × Nat :=
  let closed := close f eligible
  (close f (closed \ failed f closed), 2 + (tests f closed).card)

theorem probeRound_subset (f : CNF Nat) (eligible : Finset Nat) : (probeRound f eligible).1 ⊆ eligible :=
  (close_subset _ _).trans (Finset.sdiff_subset.trans (close_subset _ _))

theorem probeRound_sound (f : CNF Nat) (eligible : Finset Nat) :
    Feasible f (probeRound f eligible).1 ↔ Feasible f eligible := by
  refine ⟨feasible_mono (probeRound_subset _ _), ?_⟩
  intro originalWitness
  obtain ⟨selected, inside, nonempty, safe, consistent⟩ := (feasible_close f eligible).mpr originalWitness
  apply (feasible_close f _).mpr
  refine ⟨selected, ?_, nonempty, safe, consistent⟩
  intro p used
  apply Finset.mem_sdiff.mpr
  refine ⟨inside used, ?_⟩
  rintro failure
  obtain ⟨v, active, s, rfl, dead⟩ := mem_failed.mp failure
  exact witness_avoids_unsupported f _ (mem_conflicts.mp active).1 inside safe consistent s dead used

theorem probeRound_mono (f : CNF Nat) {a b : Finset Nat} (sub : a ⊆ b) :
    (probeRound f a).1 ⊆ (probeRound f b).1 := by
  apply close_mono
  intro p hp
  obtain ⟨inside, survives⟩ := Finset.mem_sdiff.mp hp
  have ordered := close_mono (f := f) sub
  refine Finset.mem_sdiff.mpr ⟨ordered inside, ?_⟩
  intro failure
  obtain ⟨v, active, sign, rfl, dead⟩ := mem_failed.mp failure
  have afterErase := close_mono (f := f) (Finset.erase_subset_erase (rail (v, !sign)) ordered)
  by_cases other : rail (v, !sign) ∈ close f a
  · have paired : v ∈ conflicts f (close f a) := by
      apply mem_conflicts.mpr
      cases sign
      · exact ⟨(mem_conflicts.mp active).1, other, inside⟩
      · exact ⟨(mem_conflicts.mp active).1, inside, other⟩
    exact survives (mem_failed.mpr ⟨v, paired, sign, rfl, fun kept => dead (afterErase kept)⟩)
  · have erase : (close f a).erase (rail (v, !sign)) = close f a := Finset.erase_eq_of_notMem other
    have kept : rail (v, sign) ∈ close f ((close f a).erase (rail (v, !sign))) := by
      simpa only [erase, close_idempotent] using inside
    exact dead (afterErase kept)

theorem probeRound_charge (f : CNF Nat) (eligible : Finset Nat) :
    (probeRound f eligible).2 = 2 + 2 * (conflicts f (close f eligible)).card := by
  have two : ({true, false} : Finset Bool).card = 2 := by decide
  simp [probeRound, tests, Finset.card_product, two, Nat.mul_comm]

def runProbes (f : CNF Nat) : Nat → Finset Nat → Finset Nat × Nat
  | 0, eligible => (eligible, 0)
  | fuel + 1, eligible =>
    let step := probeRound f eligible
    if step.1 = eligible then step
    else
      let result := runProbes f fuel step.1
      (result.1, step.2 + result.2)

theorem runProbes_subset (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) :
    (runProbes f fuel eligible).1 ⊆ eligible := by
  induction fuel generalizing eligible with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    by_cases same : (probeRound f eligible).1 = eligible
    · simp [runProbes, same]
    · exact (by simpa only [runProbes, same, ite_false] using (ih _).trans (probeRound_subset f eligible))

theorem runProbes_sound (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) :
    Feasible f (runProbes f fuel eligible).1 ↔ Feasible f eligible := by
  induction fuel generalizing eligible with
  | zero => rfl
  | succ fuel ih =>
    by_cases same : (probeRound f eligible).1 = eligible
    · simp [runProbes, same]
    · simpa only [runProbes, same, ite_false] using (ih _).trans (probeRound_sound f eligible)

private theorem runProbes_fixed (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) (bound : eligible.card < fuel) :
    (probeRound f (runProbes f fuel eligible).1).1 = (runProbes f fuel eligible).1 := by
  induction fuel generalizing eligible with
  | zero => omega
  | succ fuel ih =>
    by_cases same : (probeRound f eligible).1 = eligible
    · simp [runProbes, same]
    · have smaller := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨probeRound_subset f eligible, same⟩)
      simpa only [runProbes, same, ite_false] using ih (probeRound f eligible).1 (by omega)

theorem runProbes_charge (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) :
    (runProbes f fuel eligible).2 ≤ fuel * (2 + 2 * (conflicts f eligible).card) := by
  induction fuel generalizing eligible with
  | zero => simp [runProbes]
  | succ fuel ih =>
    have closeCount := Finset.card_le_card (conflicts_mono f (close_subset f eligible))
    have step : (probeRound f eligible).2 ≤ 2 + 2 * (conflicts f eligible).card := by
      rw [probeRound_charge]
      omega
    rw [Nat.succ_mul]
    by_cases same : (probeRound f eligible).1 = eligible
    · simp only [runProbes, same, ite_true]
      omega
    · have smaller := Finset.card_le_card (conflicts_mono f (probeRound_subset f eligible))
      have scan : 2 + 2 * (conflicts f (probeRound f eligible).1).card ≤ 2 + 2 * (conflicts f eligible).card := by omega
      have recur := (ih (probeRound f eligible).1).trans (Nat.mul_le_mul_left fuel scan)
      simp only [runProbes, same, ite_false]
      omega

def prepare (f : CNF Nat) (eligible : Finset Nat) : Finset Nat := (runProbes f (eligible.card + 1) eligible).1

theorem prepare_subset (f : CNF Nat) (eligible : Finset Nat) : prepare f eligible ⊆ eligible := runProbes_subset _ _ _

theorem prepare_sound (f : CNF Nat) (eligible : Finset Nat) : Feasible f (prepare f eligible) ↔ Feasible f eligible :=
  runProbes_sound _ _ _

theorem prepare_fixed (f : CNF Nat) (eligible : Finset Nat) : (probeRound f (prepare f eligible)).1 = prepare f eligible :=
  runProbes_fixed _ _ _ (by omega)

theorem prepare_greatest (f : CNF Nat) {fixed eligible : Finset Nat}
    (stable : (probeRound f fixed).1 = fixed) (sub : fixed ⊆ eligible) : fixed ⊆ prepare f eligible := by
  have retained (n : Nat) (allowed : Finset Nat) (inside : fixed ⊆ allowed) : fixed ⊆ (runProbes f n allowed).1 := by
    induction n generalizing allowed with
    | zero => exact inside
    | succ n ih =>
      by_cases same : (probeRound f allowed).1 = allowed
      · simpa [runProbes, same] using inside
      · have next := probeRound_mono f inside
        rw [stable] at next
        simpa only [runProbes, same, ite_false] using ih _ next
  exact retained _ _ sub

theorem prepare_of_fixed (f : CNF Nat) (eligible : Finset Nat) (stable : (probeRound f eligible).1 = eligible) :
    prepare f eligible = eligible :=
  Finset.Subset.antisymm (prepare_subset _ _) (prepare_greatest f stable (fun _ h => h))

theorem fixed_supported (f : CNF Nat) (eligible : Finset Nat) (fixed : (probeRound f eligible).1 = eligible)
    {v : Nat} (occurs : v ∈ f.vars) (s : Bool) (present : rail (v, s) ∈ eligible) :
    rail (v, s) ∈ close f (eligible.erase (rail (v, !s))) := by
  have below : eligible ⊆ close f eligible \ failed f (close f eligible) := by
    have sub : (probeRound f eligible).1 ⊆ close f eligible \ failed f (close f eligible) := close_subset _ _
    simpa only [fixed] using sub
  have closed : close f eligible = eligible :=
    Finset.Subset.antisymm (close_subset _ _) (below.trans Finset.sdiff_subset)
  by_cases other : rail (v, !s) ∈ eligible
  · by_contra dead
    have paired : v ∈ conflicts f eligible := by
      apply mem_conflicts.mpr
      cases s
      · exact ⟨occurs, other, present⟩
      · exact ⟨occurs, present, other⟩
    have avoids := (Finset.mem_sdiff.mp (below present)).2
    rw [closed] at avoids
    exact avoids (mem_failed.mpr ⟨v, paired, s, rfl, dead⟩)
  · simpa [Finset.erase_eq_of_notMem other, closed] using present

theorem fixed_excludes (f : CNF Nat) (eligible : Finset Nat) (fixed : (probeRound f eligible).1 = eligible)
    {v : Nat} (occurs : v ∈ f.vars) (s : Bool)
    (unsupported : rail (v, s) ∉ close f (eligible.erase (rail (v, !s)))) : rail (v, s) ∉ eligible :=
  fun present => unsupported (fixed_supported f eligible fixed occurs s present)

theorem fixed_of_supported (f : CNF Nat) (eligible : Finset Nat) (closed : close f eligible = eligible)
    (supported : ∀ v ∈ conflicts f eligible, ∀ s : Bool,
      rail (v, s) ∈ close f (eligible.erase (rail (v, !s)))) : (probeRound f eligible).1 = eligible := by
  have empty : failed f eligible = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨v, active, sign, _, no⟩ := mem_failed.mp hp
    exact no (supported v active sign)
  simp [probeRound, closed, empty]

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.probeRound_sound
#print axioms AutarkyConflictSearch.probeRound_mono
#print axioms AutarkyConflictSearch.runProbes_charge
#print axioms AutarkyConflictSearch.prepare_fixed
