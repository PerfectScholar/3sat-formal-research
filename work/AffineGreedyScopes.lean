import AffineBatchProjection

/-! Choosing a small pivot space is a hitting problem. Greedily add an
    entire scope only when it intersects the present span trivially.
    Each addition grows the intersection with any competing cover. -/

namespace AffineGreedyScopes

open AffinePivotDefect AffineBatchProjection Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

open Classical in
noncomputable def scan (start : Submodule F₂ V) : List (Submodule F₂ V) → Submodule F₂ V
  | [] => start
  | scope :: rest =>
    if start ⊓ scope = ⊥ then scan (start ⊔ scope) rest else scan start rest

theorem start_le_scan (start : Submodule F₂ V) (scopes : List (Submodule F₂ V)) :
    start ≤ scan start scopes := by
  classical
  induction scopes generalizing start with
  | nil => exact le_rfl
  | cons scope rest ih =>
    by_cases disjoint : start ⊓ scope = ⊥
    · simpa only [scan, ite_eq_left disjoint] using le_sup_left.trans (ih (start ⊔ scope))
    · simpa only [scan, ite_eq_right disjoint] using ih start

theorem scan_hits (start : Submodule F₂ V) (scopes : List (Submodule F₂ V))
    (nonempty : ∀ W ∈ scopes, W ≠ ⊥) : ∀ W ∈ scopes, scan start scopes ⊓ W ≠ ⊥ := by
  classical
  induction scopes generalizing start with
  | nil => simp
  | cons scope rest ih =>
    have tail (W : Submodule F₂ V) (h : W ∈ rest) : W ≠ ⊥ := nonempty W (by simp [h])
    intro W member
    rcases List.mem_cons.mp member with rfl | later
    · by_cases disjoint : start ⊓ W = ⊥
      · simp only [scan, ite_eq_left disjoint]
        have inside : W ≤ scan (start ⊔ W) rest := le_sup_right.trans (start_le_scan _ _)
        rw [inf_eq_right.mpr inside]
        exact nonempty W (by simp)
      · intro zero
        apply disjoint
        apply eq_bot_iff.mpr
        have mono : start ⊓ W ≤ scan start (W :: rest) ⊓ W :=
          inf_le_inf (start_le_scan _ _) le_rfl
        exact mono.trans (le_of_eq zero)
    · by_cases disjoint : start ⊓ scope = ⊥
      · simpa only [scan, ite_eq_left disjoint] using ih (start ⊔ scope) tail W later
      · simpa only [scan, ite_eq_right disjoint] using ih start tail W later

variable [Module.Finite F₂ V]

/-- At every addition the rank of the selected space grows by at most cap.
    The rank of its intersection with a feasible comparison space grows
    by at least one. This invariant counts both over a complete scan. -/
theorem scan_rank_balance (start best : Submodule F₂ V) (scopes : List (Submodule F₂ V))
    (cap : Nat) (bounded : ∀ W ∈ scopes, finrank F₂ W ≤ cap)
    (comparison : ∀ W ∈ scopes, W ⊓ best ≠ ⊥) :
    finrank F₂ (scan start scopes) + cap * finrank F₂ (start ⊓ best : Submodule F₂ V) ≤
      finrank F₂ start + cap * finrank F₂ (scan start scopes ⊓ best : Submodule F₂ V) := by
  classical
  induction scopes generalizing start with
  | nil => exact le_rfl
  | cons scope rest ih =>
    have remainingBound (W : Submodule F₂ V) (member : W ∈ rest) : finrank F₂ W ≤ cap :=
      bounded W (by simp [member])
    have remainingHit (W : Submodule F₂ V) (member : W ∈ rest) : W ⊓ best ≠ ⊥ :=
      comparison W (by simp [member])
    by_cases disjoint : start ⊓ scope = ⊥
    · have gain : finrank F₂ (start ⊔ scope : Submodule F₂ V) ≤ finrank F₂ start + cap := by
        have rank := Submodule.finrank_sup_add_finrank_inf_eq start scope
        rw [disjoint, finrank_bot, Nat.add_zero] at rank
        rw [rank]
        exact Nat.add_le_add_left (bounded scope (by simp)) _
      have strict : (start ⊓ best : Submodule F₂ V) < (start ⊔ scope) ⊓ best := by
        apply lt_of_le_of_ne (inf_le_inf le_sup_left le_rfl)
        intro equal
        have inside : scope ⊓ best ≤ start :=
          (inf_le_inf (le_sup_right : scope ≤ start ⊔ scope) le_rfl).trans
            ((le_of_eq equal.symm).trans inf_le_left)
        apply comparison scope (by simp)
        apply eq_bot_iff.mpr
        exact (le_inf inside inf_le_left).trans (le_of_eq disjoint)
      have progressRank : finrank F₂ (start ⊓ best : Submodule F₂ V) + 1 ≤
          finrank F₂ ((start ⊔ scope) ⊓ best : Submodule F₂ V) :=
        Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt strict)
      have progressCost := Nat.mul_le_mul_left cap progressRank
      rw [Nat.mul_add, Nat.mul_one] at progressCost
      have tail := ih (start ⊔ scope) remainingBound remainingHit
      have step : scan start (scope :: rest) = scan (start ⊔ scope) rest := by
        simp only [scan, ite_eq_left disjoint]
      rw [step]
      omega
    · have step : scan start (scope :: rest) = scan start rest := by
        simp only [scan, ite_eq_right disjoint]
      rw [step]
      exact ih start remainingBound remainingHit

theorem greedy_approximation (best : Submodule F₂ V) (scopes : List (Submodule F₂ V))
    (cap : Nat) (bounded : ∀ W ∈ scopes, finrank F₂ W ≤ cap)
    (comparison : ∀ W ∈ scopes, W ⊓ best ≠ ⊥) :
    finrank F₂ (scan ⊥ scopes) ≤ cap * finrank F₂ best := by
  have rank := scan_rank_balance (⊥ : Submodule F₂ V) best scopes cap bounded comparison
  have bound : finrank F₂ (scan ⊥ scopes ⊓ best : Submodule F₂ V) ≤ finrank F₂ best :=
    Submodule.finrank_mono inf_le_right
  have zero : finrank F₂ ((⊥ : Submodule F₂ V) ⊓ best : Submodule F₂ V) = 0 := by
    have equal : (⊥ : Submodule F₂ V) ⊓ best = ⊥ := inf_eq_left.mpr bot_le
    rw [equal, finrank_bot]
  rw [zero, finrank_bot, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at rank
  exact rank.trans (Nat.mul_le_mul_left cap bound)

theorem greedy_drops_each_rank (scopes : List (Submodule F₂ V))
    (nonempty : ∀ W ∈ scopes, W ≠ ⊥) :
    ∀ W ∈ scopes, finrank F₂ (W.map (scan ⊥ scopes).mkQ) < finrank F₂ W := by
  intro W found
  have hits := scan_hits (⊥ : Submodule F₂ V) scopes nonempty W found
  have h : (W ⊓ scan ⊥ scopes : Submodule F₂ V) ≠ ⊥ := by simpa [inf_comm] using hits
  have positive := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
  rw [finrank_bot] at positive
  have balance := map_rank_balance W (scan ⊥ scopes)
  omega

end AffineGreedyScopes

#print axioms AffineGreedyScopes.greedy_approximation
#print axioms AffineGreedyScopes.greedy_drops_each_rank
