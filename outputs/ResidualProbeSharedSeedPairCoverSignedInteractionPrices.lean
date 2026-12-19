import ResidualProbeSharedSeedPairCoverSignedInteractionPins

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open TwoPortPrices (Prices atMask)
open Cslib.Algorithms.Lean.MaxFlow

def Minimum (rows : List Term) (n : Nat) : Prop :=
  (∃ a : Assignment, score rows a = n) ∧ ∀ a : Assignment, n ≤ score rows a

def preparedPrice (rows : List Term) : Nat := (minimumCutCost rows - cutOffset rows) / 2

theorem prepared_price_exact (rows : List Term)
    (good : ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular r.2) :
    Minimum rows (preparedPrice rows) := by
  classical
  obtain ⟨valid,low⟩ := minimum_cut_spec rows
  let s := (edmondsKarpDense (network rows)).cut
  have value : minimumCutCost rows = 2 * score rows (cutAssignment rows s) + cutOffset rows :=
    network_cut_value rows s valid good
  have exactValue : preparedPrice rows = score rows (cutAssignment rows s) := by
    unfold preparedPrice
    omega
  refine ⟨⟨cutAssignment rows s,exactValue.symm⟩,?_⟩
  intro a
  have bound : minimumCutCost rows ≤ (network rows).cutCapacity (cutFrom rows a) :=
    low _ (cut_from_valid rows a)
  rw [cut_from_value rows a good] at bound
  omega

def leastPrice (xs : List Nat) : Nat := xs.foldl min xs.sum

private theorem fold_min_below (xs : List Nat) (seed : Nat) : xs.foldl min seed ≤ seed := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih => exact (ih (min seed x)).trans (min_le_left _ _)

theorem least_price_below {xs : List Nat} {n : Nat} (seen : n ∈ xs) : leastPrice xs ≤ n := by
  unfold leastPrice
  generalize xs.sum = seed
  induction xs generalizing seed with
  | nil => simp at seen
  | cons x xs ih =>
    change xs.foldl min (min seed x) ≤ n
    rcases List.mem_cons.mp seen with rfl | rest
    · exact (fold_min_below _ _).trans (min_le_right _ _)
    · exact ih rest _

private theorem fold_min_seen (xs : List Nat) (seed : Nat) :
    xs.foldl min seed = seed ∨ xs.foldl min seed ∈ xs := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    change xs.foldl min (min seed x) = seed ∨ xs.foldl min (min seed x) ∈ x :: xs
    rcases ih (min seed x) with eq | seen
    · rw [eq]
      by_cases h : seed ≤ x
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (by rw [min_eq_right (by omega)]; simp)
    · exact Or.inr (List.mem_cons_of_mem _ seen)

theorem least_price_seen {xs : List Nat} (nonempty : xs ≠ []) : leastPrice xs ∈ xs := by
  rcases fold_min_seen xs xs.sum with start | seen
  · obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have chosen := least_price_below (n := x) (xs := x :: tail) (by simp)
    change leastPrice (x :: tail) = (x :: tail).sum at start
    rw [start,List.sum_cons] at chosen
    simp [show leastPrice (x :: tail) = x by rw [start,List.sum_cons]; omega]
  · exact seen

namespace Pins

def maskPrices (cap : Nat) (rows : List Term) (xs : List Nat) : List Nat :=
  (Pendant.alternatives cap xs).map fun on => preparedPrice (rows.map (pinned xs on))

theorem mask_prices_count {cap : Nat} {rows : List Term} {xs : List Nat} (fit : xs.length ≤ cap) :
    (maskPrices cap rows xs).length = 2 ^ xs.length := by
  rw [maskPrices,List.length_map,mask_count fit]

theorem mask_minimum {cap : Nat} {rows : List Term} {xs : List Nat} {flip : Assignment}
    (fit : xs.length ≤ cap) (ready : Compatible (freeRows rows xs) flip) :
    Minimum rows (leastPrice (maskPrices cap (rows.map (conditioned flip)) xs)) := by
  let prices := maskPrices cap (rows.map (conditioned flip)) xs
  have branch (on : List Nat) :=
    prepared_price_exact ((rows.map (conditioned flip)).map (pinned xs on)) (pinned_compatible ready on)
  have nonempty : prices ≠ [] := by
    intro gone
    have count := mask_prices_count (rows := rows.map (conditioned flip)) fit
    change prices.length = 2 ^ xs.length at count
    rw [gone] at count
    have pos : 0 < 2 ^ xs.length := Nat.two_pow_pos _
    exact (Nat.ne_of_gt pos) count.symm
  refine ⟨?_,?_⟩
  · obtain ⟨on,_,value⟩ := List.mem_map.mp (least_price_seen nonempty)
    obtain ⟨a,eq⟩ := (branch on).1
    refine ⟨switch flip (pinAssignment xs on a),?_⟩
    rwa [pin_preserves_score,conditioned_score,value] at eq
  · intro a
    obtain ⟨on,seen,same⟩ := masks_complete fit (switch flip a)
    have chosen : preparedPrice ((rows.map (conditioned flip)).map (pinned xs on)) ∈ prices :=
      List.mem_map.mpr ⟨on,seen,rfl⟩
    have bound := (branch on).2 (switch flip a)
    rw [pin_preserves_score,conditioned_score,same,switch_involution] at bound
    exact (least_price_below chosen).trans bound

def localPrice (cap : Nat) (rows : List Term) : Option Nat :=
  (locate cap rows).map fun p => leastPrice (maskPrices cap (rows.map (conditioned p.2.contains)) p.1)

theorem local_price_exact {cap : Nat} {rows : List Term} {n : Nat}
    (found : localPrice cap rows = some n) : Minimum rows n := by
  obtain ⟨p,has,rfl⟩ := Option.map_eq_some_iff.mp found
  have valid := locate_sound has
  exact mask_minimum valid.1 valid.2

theorem local_price_missing (cap : Nat) (rows : List Term) :
    localPrice cap rows = none ↔ locate cap rows = none := by
  cases h : locate cap rows <;> simp [localPrice,h]

end Pins
end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
