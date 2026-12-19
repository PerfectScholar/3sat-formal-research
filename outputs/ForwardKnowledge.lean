import WitnessRepairChain

/-! A finite, reusable least closure of explicitly given implications. -/
namespace ForwardKnowledge

open Finset

variable {L : Type} [DecidableEq L]

structure Rule (L : Type) where
  body : Finset L
  head : L

def heads (rules : List (Rule L)) : Finset L := (rules.map Rule.head).toFinset

theorem heads_card_le (rules : List (Rule L)) : (heads rules).card ≤ rules.length := by
  simpa [heads] using (rules.map Rule.head).toFinset_card_le

def step (rules : List (Rule L)) (known : Finset L) : Finset L :=
  known ∪ ((rules.filter (fun r => decide (r.body ⊆ known))).map Rule.head).toFinset

theorem mem_step {rules : List (Rule L)} {known : Finset L} {a : L} :
    a ∈ step rules known ↔ a ∈ known ∨ ∃ r ∈ rules, r.body ⊆ known ∧ r.head = a := by
  simp [step, and_assoc]

theorem step_mono (rules : List (Rule L)) {s t : Finset L} (included : s ⊆ t) :
    step rules s ⊆ step rules t := by
  intro a member
  apply mem_step.mpr
  rcases mem_step.mp member with old | ⟨r, hr, body, result⟩
  · exact Or.inl (included old)
  · exact Or.inr ⟨r, hr, body.trans included, result⟩

def Closed (rules : List (Rule L)) (s : Finset L) : Prop := step rules s = s

theorem seed_step (rules : List (Rule L)) (s : Finset L) : s ⊆ step rules s :=
  subset_union_left

theorem derives_of_closed {rules : List (Rule L)} {s : Finset L} (fixed : Closed rules s)
    {r : Rule L} (member : r ∈ rules) (bodyKnown : r.body ⊆ s) : r.head ∈ s := by
  rw [← fixed]
  exact mem_step.mpr (Or.inr ⟨r, member, bodyKnown, rfl⟩)

private theorem new_head {rules : List (Rule L)} {s : Finset L} {a : L}
    (added : a ∈ step rules s) (absent : a ∉ s) : a ∈ heads rules := by
  obtain ⟨r, hr, _, same⟩ := (mem_step.mp added).resolve_left absent
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, same⟩)

def run (rules : List (Rule L)) : Nat → Finset L → Finset L
  | 0, seed => seed
  | fuel + 1, seed =>
    let next := step rules seed
    if next = seed then seed else run rules fuel next

theorem run_contains (rules : List (Rule L)) (fuel : Nat) (seed : Finset L) :
    seed ⊆ run rules fuel seed := by
  induction fuel generalizing seed with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    by_cases fixed : step rules seed = seed
    · simp [run, fixed]
    · simpa [run, fixed] using (seed_step rules seed).trans (ih (step rules seed))

theorem run_least (rules : List (Rule L)) (fuel : Nat) (seed target : Finset L)
    (fixed : Closed rules target) (included : seed ⊆ target) :
    run rules fuel seed ⊆ target := by
  induction fuel generalizing seed with
  | zero => exact included
  | succ fuel ih =>
    by_cases stays : step rules seed = seed
    · simpa [run, stays] using included
    · have nextIncluded : step rules seed ⊆ target := by
        rw [← fixed]
        exact step_mono rules included
      simpa [run, stays] using ih _ nextIncluded

theorem progress (rules : List (Rule L)) (seed : Finset L) (more : step rules seed ≠ seed) :
    (heads rules \ step rules seed).card < (heads rules \ seed).card := by
  have strictGrowth : seed ⊂ step rules seed := Finset.ssubset_iff_subset_ne.mpr
    ⟨seed_step rules seed, Ne.symm more⟩
  obtain ⟨a, new, absent⟩ := exists_of_ssubset strictGrowth
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro b remaining
    obtain ⟨head, notNew⟩ := mem_sdiff.mp remaining
    exact mem_sdiff.mpr ⟨head, fun old => notNew (seed_step rules seed old)⟩
  · intro equal
    have wasCandidate : a ∈ heads rules \ seed := mem_sdiff.mpr ⟨new_head new absent, absent⟩
    have nowCandidate : a ∈ heads rules \ step rules seed := equal.symm ▸ wasCandidate
    exact (mem_sdiff.mp nowCandidate).2 new

theorem run_closed (rules : List (Rule L)) (fuel : Nat) (seed : Finset L)
    (enough : (heads rules \ seed).card ≤ fuel) : Closed rules (run rules fuel seed) := by
  induction fuel generalizing seed with
  | zero =>
    change Closed rules seed
    apply Subset.antisymm
    · intro a present
      by_contra absent
      have wouldBe : a ∈ heads rules \ seed := mem_sdiff.mpr ⟨new_head present absent, absent⟩
      have empty := card_eq_zero.mp (Nat.le_zero.mp enough)
      simp [empty] at wouldBe
    · exact seed_step rules seed
  | succ fuel ih =>
    by_cases fixed : step rules seed = seed
    · simpa [run, fixed] using (show Closed rules seed from fixed)
    · have fewer := progress rules seed fixed
      simpa [run, fixed] using ih (step rules seed) (by omega)

def close (rules : List (Rule L)) (seed : Finset L) : Finset L :=
  run rules (heads rules \ seed).card seed

theorem close_closed (rules : List (Rule L)) (seed : Finset L) : Closed rules (close rules seed) :=
  run_closed rules _ seed le_rfl

theorem close_contains (rules : List (Rule L)) (seed : Finset L) : seed ⊆ close rules seed :=
  run_contains rules _ seed

theorem close_least (rules : List (Rule L)) {seed target : Finset L}
    (fixed : Closed rules target) (included : seed ⊆ target) : close rules seed ⊆ target :=
  run_least rules _ seed target fixed included

theorem close_mono (rules : List (Rule L)) {a b : Finset L} (included : a ⊆ b) :
    close rules a ⊆ close rules b :=
  close_least rules (close_closed rules b) (included.trans (close_contains rules b))

theorem reuse (rules : List (Rule L)) (seed extra : Finset L) :
    close rules (close rules seed ∪ extra) = close rules (seed ∪ extra) := by
  apply Subset.antisymm
  · apply close_least rules (close_closed rules _)
    exact union_subset (close_mono rules subset_union_left)
      (subset_union_right.trans (close_contains rules _))
  · exact close_mono rules (union_subset_union (close_contains rules seed) (Subset.rfl))

def All (truth : L → Prop) (facts : Finset L) : Prop := ∀ a ∈ facts, truth a

theorem close_sound (rules : List (Rule L)) (truth : L → Prop)
    (valid : ∀ r ∈ rules, All truth r.body → truth r.head)
    (seed : Finset L) (assumed : All truth seed) : All truth (close rules seed) := by
  have invariant (fuel : Nat) (initial : Finset L) (holds : All truth initial) :
      All truth (run rules fuel initial) := by
    induction fuel generalizing initial with
    | zero => exact holds
    | succ fuel ih =>
      by_cases same : step rules initial = initial
      · simpa [run, same] using holds
      · have next : All truth (step rules initial) := by
          intro a present
          rcases mem_step.mp present with old | ⟨r, member, established, rfl⟩
          · exact holds a old
          · exact valid r member (fun b hb => holds b (established hb))
        simpa [run, same] using ih _ next
  exact invariant _ seed assumed

theorem reused_missing_le (rules : List (Rule L)) (seed extra : Finset L) :
    (heads rules \ (close rules seed ∪ extra)).card ≤ (heads rules \ (seed ∪ extra)).card := by
  apply card_le_card
  intro a member
  obtain ⟨yes, no⟩ := mem_sdiff.mp member
  exact mem_sdiff.mpr ⟨yes, fun h => no (union_subset_union (close_contains rules seed) (Subset.rfl) h)⟩

theorem reuse_quota_split (rules : List (Rule L)) (seed extra : Finset L) :
    (heads rules \ (seed ∪ extra)).card =
      (heads rules \ (close rules seed ∪ extra)).card +
      ((heads rules \ (seed ∪ extra)) ∩ close rules seed).card := by
  have same :
      (heads rules \ (seed ∪ extra)) \ close rules seed =
        heads rules \ (close rules seed ∪ extra) := by
    ext a
    have implied : a ∈ seed → a ∈ close rules seed := fun old => close_contains rules seed old
    simp only [mem_sdiff, mem_union]
    tauto
  rw [← same]
  exact (card_sdiff_add_card_inter _ _).symm

def sweeps (rules : List (Rule L)) : Nat → Finset L → Nat
  | 0, _ => 0
  | fuel + 1, seed =>
    let next := step rules seed
    if next = seed then 1 else 1 + sweeps rules fuel next

theorem sweeps_le (rules : List (Rule L)) (fuel : Nat) (seed : Finset L) :
    sweeps rules fuel seed ≤ fuel := by
  induction fuel generalizing seed with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    by_cases fixed : step rules seed = seed
    · simp [sweeps, fixed]
    · have rest := ih (step rules seed)
      simp only [sweeps, fixed, ite_false]
      omega

theorem close_sweeps_le_rules (rules : List (Rule L)) (seed : Finset L) :
    sweeps rules (heads rules \ seed).card seed ≤ rules.length :=
  (sweeps_le rules _ seed).trans ((card_le_card sdiff_subset).trans (heads_card_le rules))

end ForwardKnowledge

#print axioms ForwardKnowledge.run_closed
#print axioms ForwardKnowledge.close_sound
#print axioms ForwardKnowledge.reuse
#print axioms ForwardKnowledge.reused_missing_le
#print axioms ForwardKnowledge.reuse_quota_split
#print axioms ForwardKnowledge.sweeps_le
