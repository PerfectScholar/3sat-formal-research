import AutarkyConflictSearch

/-! A collision in the conflict-only key and an exact sharing family. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib.Logic.PL Finset

private def forcedPositive : CNF Nat := [[(0, true), (1, true)], [(0, true), (1, false)]]

private def namesOf (selected : Finset Nat) (f : CNF Nat) : Finset Nat :=
  f.vars.toFinset.filter fun v => original v ∈ selected ∨ complement v ∈ selected

theorem conflict_key_collision :
    let f := forcedPositive
    let a := close f ((allMarks f).erase (complement 0))
    let b := close f ((allMarks f).erase (original 0))
    namesOf a f = namesOf b f ∧ conflicts f a = conflicts f b ∧ a.card = b.card ∧
      Feasible f a ∧ ¬Feasible f b := by
  dsimp only
  let a : Finset Nat := {2, 4, 5}
  let b : Finset Nat := {3, 4, 5}
  have rawA : (allMarks forcedPositive).erase (complement 0) = a := by decide
  have rawB : (allMarks forcedPositive).erase (original 0) = b := by decide
  have stable (allowed : Finset Nat)
      (safe : Autarky (relaxedAutarky forcedPositive) allowed (fun _ => true)) :
      close forcedPositive allowed = allowed :=
    Finset.Subset.antisymm (close_subset _ _) (close_greatest safe (fun _ h => h))
  have safeA : Autarky (relaxedAutarky forcedPositive) a (fun _ => true) := by unfold Autarky; decide
  have safeB : Autarky (relaxedAutarky forcedPositive) b (fun _ => true) := by unfold Autarky; decide
  rw [rawA, rawB, stable a safeA, stable b safeB]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact ⟨{2}, by decide, ⟨2, by simp⟩, by unfold Autarky; decide, by unfold Consistent; decide⟩
  · rintro ⟨selected, subset, ⟨p, hp⟩, safe, consistent⟩
    have pCase : p = 3 ∨ p = 4 ∨ p = 5 := by simpa [b] using subset hp
    have demands (s : Bool) : rail (1, s) ∈ selected := by
      let c : Clause Nat := [(0, true), (1, s)]
      have hc : c ∈ forcedPositive := by cases s <;> simp [c, forcedPositive]
      have needed := (relaxed_safe_iff _ _).mp safe c hc
      have h : ∃ w ∈ c, rail w ∈ selected := by
        rcases pCase with rfl | rfl | rfl
        · exact needed (0, true) (by simp [c]) false hp
        · exact needed (1, s) (by simp [c]) true hp
        · exact needed (1, s) (by simp [c]) false hp
      obtain ⟨w, hw, marked⟩ := h
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ((show rail (0, true) ∉ b by decide) (subset marked)).elim
      · exact marked
    exact consistent 1 (by decide) ⟨demands true, demands false⟩

def pairedUnits (n : Nat) : CNF Nat := (List.range n).flatMap fun v => [[(v, true)], [(v, false)]]

private def unitMarks (included : Finset Nat) : Finset Nat :=
  included.biUnion fun v => {original v, complement v}

private theorem unit_row_iff {n : Nat} {c : Clause Nat} :
    c ∈ pairedUnits n ↔ ∃ v < n, ∃ s : Bool, c = [(v, s)] := by
  rw [pairedUnits, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, row⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl
    · exact ⟨v, List.mem_range.mp hv, true, rfl⟩
    · exact ⟨v, List.mem_range.mp hv, false, rfl⟩
  · rintro ⟨v, hv, s, rfl⟩
    exact ⟨v, List.mem_range.mpr hv, by cases s <;> simp⟩

private theorem unit_name_iff {n v : Nat} : v ∈ (pairedUnits n).vars ↔ v < n := by
  constructor
  · intro used
    obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp used
    obtain ⟨w, hw, t, rfl⟩ := unit_row_iff.mp hc
    have eq : v = w := congrArg Prod.fst (List.mem_singleton.mp lit)
    simpa only [eq] using hw
  · intro bound
    exact CNF.mem_vars.mpr ⟨[(v, true)], unit_row_iff.mpr ⟨v, bound, true, rfl⟩, true, by simp⟩

private theorem unitMarks_origin {included : Finset Nat} {p : Nat} :
    p ∈ unitMarks included ↔ ∃ v ∈ included, ∃ s : Bool, p = rail (v, s) := by
  rw [unitMarks, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, inPair⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at inPair
    rcases inPair with same | same
    · exact ⟨v, hv, true, same⟩
    · exact ⟨v, hv, false, same⟩
  · rintro ⟨v, hv, s, rfl⟩
    exact ⟨v, hv, by cases s <;> simp [rail]⟩

private theorem unitMarks_mem {included : Finset Nat} {v : Nat} {s : Bool} :
    rail (v, s) ∈ unitMarks included ↔ v ∈ included := by
  constructor
  · intro used
    obtain ⟨w, hw, t, equal⟩ := unitMarks_origin.mp used
    have same : v = w := by
      cases s <;> cases t <;> simp [rail, original, complement] at equal <;> omega
    exact same.symm ▸ hw
  · intro used
    exact unitMarks_origin.mpr ⟨v, used, s, rfl⟩

private theorem unitMarks_safe (n : Nat) (included : Finset Nat) :
    Autarky (relaxedAutarky (pairedUnits n)) (unitMarks included) (fun _ => true) := by
  apply (relaxed_safe_iff _ _).mpr
  intro c hc l hl s kept
  obtain ⟨v, _, t, rfl⟩ := unit_row_iff.mp hc
  have equal : l = (v, t) := List.mem_singleton.mp hl
  subst l
  exact ⟨(v, t), by simp, unitMarks_mem.mpr (unitMarks_mem.mp kept)⟩

private theorem units_close (n : Nat) (included : Finset Nat) :
    close (pairedUnits n) (unitMarks included) = unitMarks included :=
  Finset.Subset.antisymm (close_subset _ _) (close_greatest (unitMarks_safe n included) (fun _ h => h))

private theorem units_close_erase (n : Nat) (included : Finset Nat) {v : Nat} (bound : v < n) (s : Bool) :
    close (pairedUnits n) ((unitMarks included).erase (rail (v, s))) = unitMarks (included.erase v) := by
  apply Finset.Subset.antisymm
  · intro p present
    have inside := (Finset.mem_erase.mp (close_subset _ _ present)).2
    obtain ⟨w, hw, t, rfl⟩ := unitMarks_origin.mp inside
    have different : w ≠ v := by
      rintro rfl
      have row : [(w, s)] ∈ pairedUnits n := unit_row_iff.mpr ⟨w, bound, s, rfl⟩
      obtain ⟨l, hl, hit⟩ := (relaxed_safe_iff _ _).mp (close_safe _ _) _ row (w, s) (by simp) t present
      have eq : l = (w, s) := List.mem_singleton.mp hl
      rw [eq] at hit
      exact (Finset.mem_erase.mp (close_subset _ _ hit)).1 rfl
    exact unitMarks_mem.mpr (Finset.mem_erase.mpr ⟨different, hw⟩)
  · apply close_greatest (unitMarks_safe n (included.erase v))
    intro p present
    obtain ⟨w, hw, t, rfl⟩ := unitMarks_origin.mp present
    refine Finset.mem_erase.mpr ⟨?_, unitMarks_mem.mpr (Finset.mem_erase.mp hw).2⟩
    intro same
    rw [same] at present
    exact (Finset.mem_erase.mp (unitMarks_mem.mp present)).1 rfl

private theorem unit_conflicts (n : Nat) (included : Finset Nat) (bounds : ∀ v ∈ included, v < n) :
    conflicts (pairedUnits n) (unitMarks included) = included := by
  ext v
  rw [mem_conflicts]
  constructor
  · rintro ⟨_, first, _⟩
    exact (unitMarks_mem (s := true)).mp first
  · intro used
    exact ⟨unit_name_iff.mpr (bounds v used), (unitMarks_mem (s := true)).mpr used,
      (unitMarks_mem (s := false)).mpr used⟩

/-- Both deletions remove the same pair after normalization. -/
theorem units_children_same (n : Nat) (included : Finset Nat) {v : Nat} (bound : v < n) :
    close (pairedUnits n) ((unitMarks included).erase (original v)) =
      close (pairedUnits n) ((unitMarks included).erase (complement v)) :=
  (units_close_erase n included bound true).trans (units_close_erase n included bound false).symm

private theorem pairedUnits_allMarks (n : Nat) : allMarks (pairedUnits n) = unitMarks (Finset.range n) := by
  ext v
  simp only [mem_allMarks, unitMarks_origin, unit_name_iff, Finset.mem_range]

private theorem paired_units_tree (n budget : Nat) (included : Finset Nat)
    (bounds : ∀ v ∈ included, v < n) (enough : included.card < budget) :
    (search (pairedUnits n) budget (unitMarks included)).1 = false ∧
      (search (pairedUnits n) budget (unitMarks included)).2 + 1 = 2 ^ (included.card + 1) ∧
      (searchShared (pairedUnits n) budget (unitMarks included)).2 = included.card + 1 := by
  induction budget generalizing included with
  | zero => omega
  | succ budget ih =>
    by_cases empty : included = ∅
    · subst included
      have closed : close (pairedUnits n) (unitMarks ∅) = ∅ := (units_close _ _).trans (by simp [unitMarks])
      simp [search, searchShared, closed]
    · have nonempty : included.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨x, hx⟩ := nonempty
      have marks : (unitMarks included).Nonempty := ⟨rail (x, true), unitMarks_mem.mpr hx⟩
      have found : ∃ v, pickConflict (pairedUnits n) (unitMarks included) = some v := by
        cases hp : pickConflict (pairedUnits n) (unitMarks included) with
        | none =>
          have okay := (pick_none_iff _ _).mp hp
          exact (okay x (unit_name_iff.mpr (bounds x hx))
            ⟨(unitMarks_mem (s := true)).mpr hx, (unitMarks_mem (s := false)).mpr hx⟩).elim
        | some v => exact ⟨v, rfl⟩
      obtain ⟨v, which⟩ := found
      have inJ := (unit_conflicts n included bounds) ▸ pick_mem which
      have smaller : (included.erase v).card < budget := by
        rw [Finset.card_erase_of_mem inJ]
        have positive := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have child := ih (included.erase v) (fun w hw => bounds w (Finset.mem_erase.mp hw).2) smaller
      have same (s : Bool) : search (pairedUnits n) budget ((unitMarks included).erase (rail (v, s))) =
          search (pairedUnits n) budget (unitMarks (included.erase v)) :=
        search_depends_on_close _ _ ((units_close_erase n included (bounds v inJ) s).trans (units_close _ _).symm)
      have left := same true
      have right := same false
      change search (pairedUnits n) budget ((unitMarks included).erase (original v)) = _ at left
      change search (pairedUnits n) budget ((unitMarks included).erase (complement v)) = _ at right
      have step : included.card = (included.erase v).card + 1 := by
        rw [Finset.card_erase_of_mem inJ]
        have positive := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [search, units_close, marks, ite_true, which, left, right, child.1, Bool.false_or]
      · simp only [search, units_close, marks, ite_true, which, left, right]
        have power : 2 ^ (included.card + 1) = 2 ^ ((included.erase v).card + 1) * 2 := by
          rw [step, Nat.pow_succ]
        rw [power]
        have childCount := child.2.1
        omega
      · have sibling := units_children_same n included (bounds v inJ)
        have sharedLeft : searchShared (pairedUnits n) budget ((unitMarks included).erase (original v)) =
            searchShared (pairedUnits n) budget (unitMarks (included.erase v)) :=
          shared_depends_on_close _ _ ((units_close_erase n included (bounds v inJ) true).trans (units_close _ _).symm)
        simp only [searchShared, units_close, marks, ite_true, which, sibling, sharedLeft, child.2.2]
        omega

theorem units_root_nodes (n : Nat) :
    (search (pairedUnits n) (n + 1) (allMarks (pairedUnits n))).2 + 1 = 2 ^ (n + 1) := by
  rw [pairedUnits_allMarks]
  simpa using (paired_units_tree n (n + 1) (Finset.range n) (fun _ h => Finset.mem_range.mp h)
    (by simp)).2.1

theorem units_shared_nodes (n : Nat) :
    (searchShared (pairedUnits n) (n + 1) (allMarks (pairedUnits n))).2 = n + 1 := by
  rw [pairedUnits_allMarks]
  simpa using (paired_units_tree n (n + 1) (Finset.range n) (fun _ h => Finset.mem_range.mp h)
    (by simp)).2.2

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.conflict_key_collision
#print axioms AutarkyConflictSearch.units_children_same
#print axioms AutarkyConflictSearch.units_root_nodes
#print axioms AutarkyConflictSearch.units_shared_nodes
