import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Midpoint lower bound for exact signed streaming

Let a simple graph on n ≥ 16 vertices have maximum degree D, no isolated vertices,
and edge expansion h > 0. Replace each edge uv by the clause x_u ∨ x_v.
Take any edge order and process its first ⌊|E| / 2⌋ edges. Write R for vertices with
no remaining incidence and L for the other vertices. Every suffix edge lies in L.
The suffix contains at least |E| / 2 ≥ n / 4 edges, so |L| ≥ n / (2D).

The exact streaming weight at a live assignment is the number of compatible
assignments on R. For this input, rejecting pieces fix their edge endpoints to zero.
Intersection takes the union of the fixed coordinate sets. Projection forgets retired
coordinates, multiplying by two for each forgotten free coordinate. Starting from the
empty key, every key therefore remains an indicator that a set of live coordinates
are zero. Evaluating such an expansion at a live zero set sums the coefficients of
all its subsets. The kernel-checked uniqueness result below applies to that sum.

Set ε = 1 / (32 D (D + 1)) and K = 2 D (D + 1). A greedy induced matching retains
at least one edge per K candidates. Choosing an edge deletes candidates touching the
closed neighborhoods of its two endpoints, which contain at most 2(D + 1) vertices
with at most D incident edges each. All conflicts here use the full graph.

* If |R| ≥ εn, the smaller side of the cut (R, L) has size at least εn. At least
  hεn edges cross, and all of them have been processed. Take an induced matching in
  those edges. Its selected live endpoints are independent and its selected retired
  endpoints form an independent zero set that blocks every selected live endpoint.
  Fix all other live vertices to one. The graph crossing theorem below forces at
  least 2^(hεn/K) nonzero keys in the original expansion.
* If |R| < εn, remove R and all its neighbors from the candidate prefix graph.
  At most D(D + 1)|R| edges are lost. The prefix started with at least n / 4 - 1
  edges, so at least n / 8 remain. An induced matching there has at least n / (8K)
  edges. Fix every live vertex outside its endpoints to one. The only surviving
  constraints involve either a matching edge or retired vertices. The count of
  admissible retired assignments is a positive constant because the all-one
  assignment is accepted. The graph matching theorem below forces at least
  2^(n/(8K)) nonzero keys.

Thus the explicit coefficient table contains at least 2^(c n) keys at the midpoint,
where c = min(hε/K, 1/(8K)). Constant-degree expander families give a fixed c > 0.
The graph size estimates above are given as a mathematical argument. Lean checks
coefficient uniqueness, the two graph implications, and the generic greedy bound.
The statement concerns exact flat coordinate expansions of model-count weights.
-/

namespace AffineStreamOrderLower

open Finset
open scoped BigOperators

variable {ι H : Type*} [DecidableEq ι]

/-- Evaluate the signed sum of the indicators that all coordinates of a key are zero. -/
def evaluate (coeff : Finset ι → ℤ) (zeros : Finset ι) : ℤ :=
  ∑ key ∈ zeros.powerset, coeff key

/-- Fixing every coordinate outside a set to one preserves uniqueness on its subsets. -/
theorem coefficient_eq_of_evaluate_eq (coeff other : Finset ι → ℤ) (selected : Finset ι)
    (agree : ∀ zeros ⊆ selected, evaluate coeff zeros = evaluate other zeros) :
    ∀ key ⊆ selected, coeff key = other key := by
  intro key
  refine key.strongInductionOn ?_
  intro key ih
  have self : key ∈ key.powerset := mem_powerset_self _
  intro inside
  have rest : (∑ proper ∈ key.powerset.erase key, coeff proper) =
      ∑ proper ∈ key.powerset.erase key, other proper := by
    refine sum_congr rfl fun proper present => ?_
    obtain ⟨different, belongs⟩ := mem_erase.mp present
    have included := mem_powerset.mp belongs
    exact ih proper (Finset.ssubset_iff_subset_ne.mpr ⟨included, different⟩)
      (included.trans inside)
  have same := agree key inside
  unfold evaluate at same
  rw [← sum_erase_add _ _ self, ← sum_erase_add _ _ self, rest] at same
  exact add_left_cancel same

def support [Fintype ι] (coeff : Finset ι → ℤ) : Finset (Finset ι) :=
  univ.filter fun key => coeff key ≠ 0

/-- A hidden assignment allows exactly the live zero sets disjoint from its blocked set. -/
def avoidanceCoeff (blocked key : Finset ι) : ℤ :=
  if key ⊆ blocked then (-1 : ℤ) ^ key.card else 0

theorem evaluate_avoidanceCoeff (blocked zeros : Finset ι) :
    evaluate (avoidanceCoeff blocked) zeros = if zeros ∩ blocked = ∅ then 1 else 0 := by
  have filtered : zeros.powerset.filter (fun key => key ⊆ blocked) =
      (zeros ∩ blocked).powerset := by
    ext key
    simp only [mem_filter, mem_powerset]
    exact subset_inter_iff.symm
  unfold evaluate avoidanceCoeff
  rw [← sum_filter, filtered, sum_powerset_neg_one_pow_card]

def crossingWeight (patterns : Finset H) (blocked : H → Finset ι) (zeros : Finset ι) : ℤ :=
  ∑ pattern ∈ patterns, if zeros ∩ blocked pattern = ∅ then 1 else 0

def crossingCoeff (patterns : Finset H) (blocked : H → Finset ι) (key : Finset ι) : ℤ :=
  ∑ pattern ∈ patterns, avoidanceCoeff (blocked pattern) key

theorem evaluate_crossingCoeff (patterns : Finset H) (blocked : H → Finset ι)
    (zeros : Finset ι) :
    evaluate (crossingCoeff patterns blocked) zeros = crossingWeight patterns blocked zeros := by
  unfold evaluate crossingCoeff crossingWeight
  rw [sum_comm]
  exact sum_congr rfl fun pattern _ => evaluate_avoidanceCoeff (blocked pattern) zeros

theorem crossingCoeff_formula (patterns : Finset H) (blocked : H → Finset ι)
    (key : Finset ι) : crossingCoeff patterns blocked key =
      (↑(patterns.filter fun pattern => key ⊆ blocked pattern).card : ℤ) *
        (-1 : ℤ) ^ key.card := by
  unfold crossingCoeff avoidanceCoeff
  rw [← sum_filter]
  simp

/-- A single compatible hidden assignment that blocks every selected coordinate forces
    all monomials on those coordinates to survive, since all contributing signs agree. -/
theorem crossing_support_lower [Fintype ι] (coeff : Finset ι → ℤ) (selected : Finset ι)
    (patterns : Finset H) (blocked : H → Finset ι)
    (agree : ∀ zeros ⊆ selected, evaluate coeff zeros = crossingWeight patterns blocked zeros)
    (cover : ∃ pattern ∈ patterns, selected ⊆ blocked pattern) :
    2 ^ selected.card ≤ (support coeff).card := by
  obtain ⟨pattern, present, covers⟩ := cover
  have unique := coefficient_eq_of_evaluate_eq coeff (crossingCoeff patterns blocked) selected
    (fun zeros inside => (agree zeros inside).trans
      (evaluate_crossingCoeff patterns blocked zeros).symm)
  rw [← card_powerset]
  apply card_le_card
  intro key belongs
  have inside := mem_powerset.mp belongs
  have pos : 0 < (patterns.filter fun candidate => key ⊆ blocked candidate).card :=
    card_pos.mpr ⟨pattern, mem_filter.mpr ⟨present, inside.trans covers⟩⟩
  simp only [support, mem_filter, mem_univ, true_and]
  rw [unique key inside, crossingCoeff_formula]
  exact mul_ne_zero (by exact_mod_cast pos.ne') (pow_ne_zero _ (by decide))

def matchingWeight (blocks : Finset (Finset ι)) (scale : ℤ) (zeros : Finset ι) : ℤ :=
  if blocks.filter (fun block => block ⊆ zeros) = ∅ then scale else 0

def matchingCoeff (blocks : Finset (Finset ι)) (scale : ℤ) (key : Finset ι) : ℤ :=
  ∑ subset ∈ blocks.powerset.filter (fun subset => subset.biUnion id = key),
    (-1 : ℤ) ^ subset.card * scale

theorem evaluate_matchingCoeff (blocks : Finset (Finset ι)) (scale : ℤ) (zeros : Finset ι) :
    evaluate (matchingCoeff blocks scale) zeros = matchingWeight blocks scale zeros := by
  unfold evaluate matchingCoeff matchingWeight
  simp only [sum_filter]
  rw [sum_comm]
  have inner (subset : Finset (Finset ι)) :
      (∑ key ∈ zeros.powerset,
        if subset.biUnion id = key then (-1 : ℤ) ^ subset.card * scale else 0) =
      if subset.biUnion id ⊆ zeros then (-1 : ℤ) ^ subset.card * scale else 0 := by
    rw [← sum_filter]
    by_cases included : subset.biUnion id ⊆ zeros
    · have filtered : zeros.powerset.filter (fun key => subset.biUnion id = key) =
          {subset.biUnion id} := by
        ext key
        simp only [mem_filter, mem_powerset, mem_singleton]
        constructor
        · exact fun h => h.2.symm
        · rintro rfl
          exact ⟨included, rfl⟩
      simp [filtered, included]
    · have filtered : zeros.powerset.filter (fun key => subset.biUnion id = key) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro key present
        obtain ⟨inZeros, rfl⟩ := mem_filter.mp present
        exact included (mem_powerset.mp inZeros)
      simp [filtered, included]
  simp only [inner]
  rw [← sum_filter]
  have filtered : blocks.powerset.filter (fun subset => subset.biUnion id ⊆ zeros) =
      (blocks.filter (fun block => block ⊆ zeros)).powerset := by
    ext subset
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨inside, covered⟩ block present
      exact mem_filter.mpr
        ⟨inside present, fun coord used => covered (mem_biUnion.mpr ⟨block, present, used⟩)⟩
    · intro inside
      refine ⟨fun block present => (mem_filter.mp (inside present)).1, ?_⟩
      intro coord used
      obtain ⟨block, present, belongs⟩ := mem_biUnion.mp used
      exact (mem_filter.mp (inside present)).2 belongs
  rw [filtered, ← sum_mul, sum_powerset_neg_one_pow_card]
  split <;> simp_all

private theorem matching_key_injOn (blocks : Finset (Finset ι))
    (nonempty : ∀ block ∈ blocks, Finset.Nonempty block)
    (separate : ∀ left ∈ blocks, ∀ right ∈ blocks, left ≠ right → Disjoint left right) :
    Set.InjOn (fun subset : Finset (Finset ι) => subset.biUnion id) blocks.powerset := by
  have transfer (first second : Finset (Finset ι)) (hf : first ⊆ blocks) (hs : second ⊆ blocks)
      (keys : first.biUnion id = second.biUnion id) : first ⊆ second := by
    intro left present
    obtain ⟨coord, used⟩ := nonempty left (hf present)
    have inSecond : coord ∈ second.biUnion id := by
      rw [← keys]
      exact mem_biUnion.mpr ⟨left, present, used⟩
    obtain ⟨right, rightPresent, rightUsed⟩ := mem_biUnion.mp inSecond
    have same : left = right := by
      by_contra different
      exact disjoint_left.mp (separate left (hf present) right (hs rightPresent) different)
        used rightUsed
    exact same ▸ rightPresent
  intro a ha b hb same
  have insideA := mem_powerset.mp ha
  have insideB := mem_powerset.mp hb
  exact Subset.antisymm (transfer a b insideA insideB same)
    (transfer b a insideB insideA same.symm)

/-- Each subset of the disjoint nonempty blocks yields a distinct nonzero key. -/
theorem matching_support_lower [Fintype ι] (coeff : Finset ι → ℤ)
    (blocks : Finset (Finset ι)) (scale : ℤ) (scale_ne : scale ≠ 0)
    (nonempty : ∀ block ∈ blocks, Finset.Nonempty block)
    (separate : ∀ left ∈ blocks, ∀ right ∈ blocks, left ≠ right → Disjoint left right)
    (agree : ∀ zeros ⊆ blocks.biUnion id,
      evaluate coeff zeros = matchingWeight blocks scale zeros) :
    2 ^ blocks.card ≤ (support coeff).card := by
  let key (subset : Finset (Finset ι)) := subset.biUnion id
  have injective : Set.InjOn key blocks.powerset := matching_key_injOn blocks nonempty separate
  have unique := coefficient_eq_of_evaluate_eq coeff (matchingCoeff blocks scale)
    (blocks.biUnion id) (fun zeros inside => (agree zeros inside).trans
      (evaluate_matchingCoeff blocks scale zeros).symm)
  rw [← card_powerset, ← card_image_of_injOn injective]
  apply card_le_card
  intro result present
  obtain ⟨subset, belongs, rfl⟩ := mem_image.mp present
  have contained : key subset ⊆ blocks.biUnion id := by
    intro coord used
    obtain ⟨block, inSubset, inBlock⟩ := mem_biUnion.mp used
    exact mem_biUnion.mpr ⟨block, mem_powerset.mp belongs inSubset, inBlock⟩
  have singleton : blocks.powerset.filter (fun candidate => key candidate = key subset) =
      {subset} := by
    ext candidate
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨inPowerset, equal⟩
      exact injective inPowerset belongs equal
    · rintro rfl
      exact ⟨belongs, rfl⟩
  simp only [support, mem_filter, mem_univ, true_and]
  rw [unique _ contained]
  unfold matchingCoeff
  change (∑ candidate ∈ blocks.powerset.filter (fun candidate => key candidate = key subset),
    (-1 : ℤ) ^ candidate.card * scale) ≠ 0
  rw [singleton, sum_singleton]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) scale_ne

section Graph

/-- Accept a zero set when no edge of the monotone formula is entirely zero. -/
def accepted (edges : Finset (Finset ι)) (zeros : Finset ι) : Prop :=
  edges.filter (fun edge => edge ⊆ zeros) = ∅

instance (edges : Finset (Finset ι)) (zeros : Finset ι) : Decidable (accepted edges zeros) :=
  inferInstanceAs (Decidable (_ = (∅ : Finset (Finset ι))))

theorem accepted_iff (edges : Finset (Finset ι)) (zeros : Finset ι) :
    accepted edges zeros ↔ ∀ edge ∈ edges, ¬ edge ⊆ zeros := by
  unfold accepted
  simp only [eq_empty_iff_forall_notMem, mem_filter]
  exact forall_congr' fun _ => not_and

theorem accepted_subset {edges : Finset (Finset ι)} {u v : Finset ι} (inside : u ⊆ v)
    (accept : accepted edges v) : accepted edges u :=
  (accepted_iff _ _).mpr fun edge present bad =>
    (accepted_iff _ _).mp accept edge present (bad.trans inside)

def prefixWeight (edges : Finset (Finset ι)) (retired zeros : Finset ι) : ℤ :=
  ∑ hidden ∈ retired.powerset, if accepted edges (zeros ∪ hidden) then 1 else 0

/-- The existence of a retired completion is determined by the live zero set alone.
    Assigning every retired coordinate one supplies a completion whenever it exists. -/
theorem prefixWeight_pos_iff_accepted (edges : Finset (Finset ι)) (retired zeros : Finset ι) :
    0 < prefixWeight edges retired zeros ↔ accepted edges zeros := by
  constructor
  · intro positive
    by_contra rejects
    have zero : prefixWeight edges retired zeros = 0 := by
      unfold prefixWeight
      apply sum_eq_zero
      intro hidden _
      have denied : ¬ accepted edges (zeros ∪ hidden) :=
        fun accepts => rejects (accepted_subset subset_union_left accepts)
      simp [denied]
    rw [zero] at positive
    exact (lt_irrefl _ positive).elim
  · intro accepts
    have emptyPresent : ∅ ∈ retired.powerset := mem_powerset.mpr (empty_subset _)
    have witness :
        (if accepted edges (zeros ∪ (∅ : Finset ι)) then (1 : ℤ) else 0) ≤
          prefixWeight edges retired zeros :=
      single_le_sum (f := fun hidden => if accepted edges (zeros ∪ hidden) then 1 else 0)
        (fun hidden _ => by split <;> decide) emptyPresent
    have one : (1 : ℤ) ≤ prefixWeight edges retired zeros := by
      simpa [accepts] using witness
    exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) one

def hiddenPatterns (edges : Finset (Finset ι)) (retired : Finset ι) : Finset (Finset ι) :=
  retired.powerset.filter (accepted edges)

variable [Fintype ι]

def blockedBy (edges : Finset (Finset ι)) (hidden : Finset ι) : Finset ι :=
  univ.filter fun vertex => ¬ accepted edges (insert vertex hidden)

private theorem accepted_union_crossing (edges : Finset (Finset ι))
    (binary : ∀ edge ∈ edges, edge.card = 2) {zeros hidden : Finset ι}
    (acceptZeros : accepted edges zeros) :
    accepted edges (zeros ∪ hidden) ↔
      accepted edges hidden ∧ zeros ∩ blockedBy edges hidden = ∅ := by
  rw [← disjoint_iff_inter_eq_empty]
  constructor
  · intro accept
    refine ⟨accepted_subset subset_union_right accept, disjoint_left.mpr ?_⟩
    intro vertex inZeros blocked
    have inserts : insert vertex hidden ⊆ zeros ∪ hidden := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_union_left _ inZeros
      · exact mem_union_right _ hx
    exact (mem_filter.mp blocked).2 (accepted_subset inserts accept)
  · rintro ⟨acceptHidden, disjoint⟩
    have avoid (x : ι) (inZeros : x ∈ zeros) : accepted edges (insert x hidden) := by
      by_contra no
      exact disjoint_left.mp disjoint inZeros (mem_filter.mpr ⟨mem_univ _, no⟩)
    refine (accepted_iff _ _).mpr fun edge present bad => ?_
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (binary edge present)
    have hu := mem_union.mp (bad (by simp : u ∈ ({u, v} : Finset ι)))
    have hv := mem_union.mp (bad (by simp : v ∈ ({u, v} : Finset ι)))
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (accepted_iff _ _).mp acceptZeros _ present
        (insert_subset hu (singleton_subset_iff.mpr hv))
    · exact (accepted_iff _ _).mp (avoid u hu) _ present
        (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hv)))
    · exact (accepted_iff _ _).mp (avoid v hv) _ present
        (insert_subset (mem_insert_of_mem hu) (singleton_subset_iff.mpr (mem_insert_self _ _)))
    · exact (accepted_iff _ _).mp acceptHidden _ present
        (insert_subset hu (singleton_subset_iff.mpr hv))

private theorem prefixWeight_eq_crossingWeight (edges : Finset (Finset ι))
    (binary : ∀ edge ∈ edges, edge.card = 2) (retired zeros : Finset ι)
    (acceptZeros : accepted edges zeros) :
    prefixWeight edges retired zeros =
      crossingWeight (hiddenPatterns edges retired) (blockedBy edges) zeros := by
  unfold prefixWeight crossingWeight hiddenPatterns
  rw [sum_filter]
  apply sum_congr rfl
  intro hidden _
  by_cases accept : accepted edges hidden <;>
    simp [accepted_union_crossing edges binary acceptZeros, accept]

/-- An independent set of retired vertices adjacent to every selected live vertex forces
    all selected-variable monomials to occur, provided the live vertices are independent. -/
theorem graph_crossing_support_lower (coeff : Finset ι → ℤ) (edges : Finset (Finset ι))
    (binary : ∀ edge ∈ edges, edge.card = 2) (retired selected hidden : Finset ι)
    (liveIndependent : accepted edges selected) (hiddenIndependent : accepted edges hidden)
    (isRetired : hidden ⊆ retired)
    (reaches : ∀ v ∈ selected, ∃ w ∈ hidden, ({v, w} : Finset ι) ∈ edges)
    (agree : ∀ zeros ⊆ selected, evaluate coeff zeros = prefixWeight edges retired zeros) :
    2 ^ selected.card ≤ (support coeff).card := by
  apply crossing_support_lower coeff selected (hiddenPatterns edges retired) (blockedBy edges)
  · intro zeros inside
    exact (agree zeros inside).trans
      (prefixWeight_eq_crossingWeight edges binary retired zeros
        (accepted_subset inside liveIndependent))
  · refine ⟨hidden, mem_filter.mpr ⟨mem_powerset.mpr isRetired, hiddenIndependent⟩, ?_⟩
    intro v belongs
    obtain ⟨w, inHidden, adjacent⟩ := reaches v belongs
    refine mem_filter.mpr ⟨mem_univ _, fun avoid => ?_⟩
    exact (accepted_iff _ _).mp avoid _ adjacent (by simp [inHidden])

omit [Fintype ι] in
private theorem accepted_union_matching (edges blocks : Finset (Finset ι))
    (retired zeros hidden : Finset ι) (blocksFromEdges : blocks ⊆ edges)
    (apart : Disjoint (blocks.biUnion id) retired)
    (localEdges : ∀ edge ∈ edges, edge ⊆ blocks.biUnion id ∪ retired →
      edge ⊆ retired ∨ edge ∈ blocks)
    (hzeros : zeros ⊆ blocks.biUnion id) (hhidden : hidden ⊆ retired) :
    accepted edges (zeros ∪ hidden) ↔ accepted edges hidden ∧ accepted blocks zeros := by
  constructor
  · intro accept
    refine ⟨accepted_subset subset_union_right accept, (accepted_iff _ _).mpr ?_⟩
    exact fun edge inBlocks bad =>
      (accepted_iff _ _).mp accept edge (blocksFromEdges inBlocks) (bad.trans subset_union_left)
  · rintro ⟨acceptHidden, acceptZeros⟩
    refine (accepted_iff _ _).mpr fun edge present bad => ?_
    rcases localEdges edge present (bad.trans (union_subset_union hzeros hhidden)) with hr | hb
    · apply (accepted_iff _ _).mp acceptHidden edge present
      intro v hv
      rcases mem_union.mp (bad hv) with hz | hh
      · exact False.elim (disjoint_left.mp apart (hzeros hz) (hr hv))
      · exact hh
    · apply (accepted_iff _ _).mp acceptZeros edge hb
      intro v hv
      rcases mem_union.mp (bad hv) with hz | hh
      · exact hz
      · exact False.elim (disjoint_left.mp apart (mem_biUnion.mpr ⟨edge, hb, hv⟩) (hhidden hh))

omit [Fintype ι] in
private theorem prefixWeight_eq_matchingWeight (edges blocks : Finset (Finset ι))
    (retired zeros : Finset ι) (blocksFromEdges : blocks ⊆ edges)
    (apart : Disjoint (blocks.biUnion id) retired)
    (localEdges : ∀ edge ∈ edges, edge ⊆ blocks.biUnion id ∪ retired →
      edge ⊆ retired ∨ edge ∈ blocks)
    (hzeros : zeros ⊆ blocks.biUnion id) :
    prefixWeight edges retired zeros =
      matchingWeight blocks (↑(hiddenPatterns edges retired).card) zeros := by
  unfold prefixWeight matchingWeight
  change (∑ hidden ∈ retired.powerset, if accepted edges (zeros ∪ hidden) then 1 else 0) =
    if accepted blocks zeros then (↑(hiddenPatterns edges retired).card : ℤ) else 0
  have rewrite (hidden : Finset ι) (present : hidden ∈ retired.powerset) :
      accepted edges (zeros ∪ hidden) ↔ accepted edges hidden ∧ accepted blocks zeros :=
    accepted_union_matching edges blocks retired zeros hidden blocksFromEdges apart localEdges
      hzeros (mem_powerset.mp present)
  by_cases accept : accepted blocks zeros
  · rw [ite_eq_left accept]
    rw [show (↑(hiddenPatterns edges retired).card : ℤ) =
        ∑ hidden ∈ retired.powerset, if accepted edges hidden then 1 else 0 by
      rw [← sum_filter]
      simp [hiddenPatterns]]
    exact sum_congr rfl fun hidden present => by simp [rewrite hidden present, accept]
  · rw [ite_eq_right accept, ← sum_const_zero]
    exact sum_congr rfl fun hidden present => by simp [rewrite hidden present, accept]

/-- Selected disjoint live edges, with no edges to retired vertices or among different
    selected edges, force each union of selected edges to occur as a coefficient key. -/
theorem graph_matching_support_lower (coeff : Finset ι → ℤ)
    (edges blocks : Finset (Finset ι)) (retired : Finset ι)
    (nonempty : ∀ edge ∈ edges, Finset.Nonempty edge) (blocksFromEdges : blocks ⊆ edges)
    (apart : Disjoint (blocks.biUnion id) retired)
    (separate : ∀ left ∈ blocks, ∀ right ∈ blocks, left ≠ right → Disjoint left right)
    (localEdges : ∀ edge ∈ edges, edge ⊆ blocks.biUnion id ∪ retired →
      edge ⊆ retired ∨ edge ∈ blocks)
    (agree : ∀ zeros ⊆ blocks.biUnion id, evaluate coeff zeros = prefixWeight edges retired zeros) :
    2 ^ blocks.card ≤ (support coeff).card := by
  have positive : 0 < (hiddenPatterns edges retired).card := by
    apply card_pos.mpr
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    exact (accepted_iff _ _).mpr fun edge present =>
      fun bad => (nonempty edge present).ne_empty (subset_empty.mp bad)
  apply matching_support_lower coeff blocks (↑(hiddenPatterns edges retired).card : ℤ)
    (by exact_mod_cast positive.ne') (fun edge present => nonempty edge (blocksFromEdges present))
    separate
  intro zeros hzeros
  exact (agree zeros hzeros).trans
    (prefixWeight_eq_matchingWeight edges blocks retired zeros blocksFromEdges apart localEdges hzeros)

end Graph

/-- Keep a candidate and remove its conflicts. If a step removes at most cap candidates,
    the process keeps a pairwise compatible subset of size at least candidates.card / cap. -/
theorem greedy_conflict_bound {E : Type*} [DecidableEq E]
    (conflict : E → E → Prop) [DecidableRel conflict]
    (reflexive : ∀ e, conflict e e) (symmetric : ∀ ⦃a b⦄, conflict a b → conflict b a)
    (cap : ℕ) (candidates : Finset E)
    (bounded : ∀ edge ∈ candidates, (candidates.filter (conflict edge)).card ≤ cap) :
    ∃ chosen ⊆ candidates, (∀ a ∈ chosen, ∀ b ∈ chosen, a ≠ b → ¬ conflict a b) ∧
      candidates.card ≤ cap * chosen.card := by
  revert bounded
  refine candidates.strongInductionOn ?_
  intro pool ih bounded
  by_cases hasEdge : pool.Nonempty
  · obtain ⟨pivot, present⟩ := hasEdge
    let next := pool.filter fun edge => ¬ conflict pivot edge
    have nextInside : next ⊆ pool := filter_subset _ _
    have gone : pivot ∉ next := fun h => (mem_filter.mp h).2 (reflexive _)
    have strict : next ⊂ pool := Finset.ssubset_iff_subset_ne.mpr
      ⟨nextInside, fun equal => gone (equal ▸ present)⟩
    have nextBounded (edge : E) (inNext : edge ∈ next) :
        (next.filter (conflict edge)).card ≤ cap :=
      (card_le_card (filter_subset_filter _ nextInside)).trans (bounded edge (nextInside inNext))
    obtain ⟨chosen, chosenInside, independent, enough⟩ := ih next strict nextBounded
    have pivotNew : pivot ∉ chosen := fun h => gone (chosenInside h)
    refine ⟨insert pivot chosen, insert_subset present (chosenInside.trans nextInside), ?_, ?_⟩
    · intro a ha b hb different
      have casesA := mem_insert.mp ha
      have casesB := mem_insert.mp hb
      rcases casesA with rfl | inA <;> rcases casesB with rfl | inB
      · exact False.elim (different rfl)
      · exact (mem_filter.mp (chosenInside inB)).2
      · exact fun bad => (mem_filter.mp (chosenInside inA)).2 (symmetric bad)
      · exact independent a inA b inB different
    · calc
        pool.card = (pool.filter (conflict pivot)).card + next.card :=
          (card_filter_add_card_filter_not (s := pool) (conflict pivot)).symm
        _ ≤ cap + cap * chosen.card := Nat.add_le_add (bounded pivot present) enough
        _ = cap * (insert pivot chosen).card := by
          rw [card_insert_of_notMem pivotNew, Nat.mul_succ, Nat.add_comm]
  · have empty : pool = ∅ := not_nonempty_iff_eq_empty.mp hasEdge
    subst pool
    exact ⟨∅, by simp, by simp, by simp⟩

end AffineStreamOrderLower

#print axioms AffineStreamOrderLower.coefficient_eq_of_evaluate_eq
#print axioms AffineStreamOrderLower.graph_crossing_support_lower
#print axioms AffineStreamOrderLower.graph_matching_support_lower
#print axioms AffineStreamOrderLower.greedy_conflict_bound
#print axioms AffineStreamOrderLower.prefixWeight_pos_iff_accepted
