import AutarkySignatureBudget

/-! A closure test for preserving relaxed witnesses by projection. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

def retainedHeads (c : Clause Nat) (target : Finset Nat) : Finset Nat :=
  (c.toFinset.image rail) ∩ target

theorem mem_retainedHeads {c : Clause Nat} {target : Finset Nat} {p : Nat} :
    p ∈ retainedHeads c target ↔ p ∈ target ∧ ∃ l ∈ c, rail l = p := by
  simp [retainedHeads, and_comm]

def projectionRow (f : CNF Nat) (source target : Finset Nat) (c : Clause Nat) : Bool :=
  let remaining := close f (source \ retainedHeads c target)
  c.all fun l =>
    decide (rail (l.1, true) ∈ target → rail (l.1, true) ∉ remaining) &&
    decide (rail (l.1, false) ∈ target → rail (l.1, false) ∉ remaining)

theorem projectionRow_iff (f : CNF Nat) (source target : Finset Nat) (c : Clause Nat) :
    projectionRow f source target c = true ↔
      ∀ l ∈ c, ∀ s : Bool, rail (l.1, s) ∈ target →
        rail (l.1, s) ∉ close f (source \ retainedHeads c target) := by
  simp only [projectionRow, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro check l hl s
    cases s
    · exact (check l hl).2
    · exact (check l hl).1
  · intro check l hl
    exact ⟨check l hl true, check l hl false⟩

def projectionCheck (f : CNF Nat) (source target : Finset Nat) : Bool :=
  decide (close f (source \ target) = ∅) && f.all (projectionRow f source target)

theorem projectionCheck_conditions (f : CNF Nat) (source target : Finset Nat) :
    projectionCheck f source target = true ↔
      close f (source \ target) = ∅ ∧ ∀ c ∈ f, projectionRow f source target c = true := by
  simp [projectionCheck, List.all_eq_true]

def PreservesRelaxedProjection (f : CNF Nat) (source target : Finset Nat) : Prop :=
  ∀ selected : Finset Nat, selected ⊆ source → selected.Nonempty →
    Autarky (relaxedAutarky f) selected (fun _ => true) →
    (selected ∩ target).Nonempty ∧ Autarky (relaxedAutarky f) (selected ∩ target) (fun _ => true)

theorem projectionCheck_exact (f : CNF Nat) (source target : Finset Nat) :
    projectionCheck f source target = true ↔ PreservesRelaxedProjection f source target := by
  rw [projectionCheck_conditions]
  constructor
  · rintro ⟨nonemptyCheck, rows⟩ selected below used safe
    constructor
    · by_contra empty
      have inDifference : selected ⊆ source \ target := by
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨below hp, fun ht => empty ⟨p, Finset.mem_inter.mpr ⟨hp, ht⟩⟩⟩
      have retained := close_greatest safe inDifference
      rw [nonemptyCheck] at retained
      obtain ⟨p, hp⟩ := used
      exact notMem_empty p (retained hp)
    · apply (relaxed_safe_iff f _).mpr
      intro c hc l hl s present
      by_contra noHead
      have inDifference : selected ⊆ source \ retainedHeads c target := by
        intro p hp
        refine Finset.mem_sdiff.mpr ⟨below hp, ?_⟩
        rintro hit
        obtain ⟨ht, w, hw, rfl⟩ := mem_retainedHeads.mp hit
        exact noHead ⟨w, hw, Finset.mem_inter.mpr ⟨hp, ht⟩⟩
      obtain ⟨hs, ht⟩ := Finset.mem_inter.mp present
      exact (projectionRow_iff f source target c).mp (rows c hc) l hl s ht
        (close_greatest safe inDifference hs)
  · intro projects
    constructor
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p used
      let selected := close f (source \ target)
      have below := close_subset f (source \ target)
      obtain ⟨⟨q, kept⟩, _⟩ := projects selected (below.trans Finset.sdiff_subset)
        ⟨p, used⟩ (close_safe f _)
      obtain ⟨hs, ht⟩ := Finset.mem_inter.mp kept
      exact (Finset.mem_sdiff.mp (below hs)).2 ht
    · intro c hc
      apply (projectionRow_iff f source target c).mpr
      intro l hl s ht present
      let selected := close f (source \ retainedHeads c target)
      have below := close_subset f (source \ retainedHeads c target)
      have safe := (projects selected (below.trans Finset.sdiff_subset) ⟨_, present⟩ (close_safe f _)).2
      obtain ⟨w, hw, hit⟩ := (relaxed_safe_iff f _).mp safe c hc l hl s (Finset.mem_inter.mpr ⟨present, ht⟩)
      obtain ⟨hs, retained⟩ := Finset.mem_inter.mp hit
      exact (Finset.mem_sdiff.mp (below hs)).2 (mem_retainedHeads.mpr ⟨retained, w, hw, rfl⟩)

theorem projectionCheck_feasible {f : CNF Nat} {source target : Finset Nat}
    (check : projectionCheck f source target = true) (hasSource : Feasible f source) : Feasible f target := by
  obtain ⟨selected, below, used, safe, consistent⟩ := hasSource
  obtain ⟨usedProjection, safeProjection⟩ := (projectionCheck_exact f source target).mp check selected below used safe
  exact ⟨selected ∩ target, Finset.inter_subset_right, usedProjection, safeProjection, fun v hv both =>
    consistent v hv ⟨(Finset.mem_inter.mp both.1).1, (Finset.mem_inter.mp both.2).1⟩⟩

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.projectionCheck_exact
#print axioms AutarkyConflictSearch.projectionCheck_feasible
