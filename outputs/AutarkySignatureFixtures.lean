import AutarkySignatureBudget

/-! A growing equality family with exactly one normalized conflict signature. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

def equalityStar (n : Nat) : CNF Nat :=
  (List.range n).flatMap (fun i => [[(0, true), (i + 1, false)], [(0, false), (i + 1, true)]])

private theorem star_row (n : Nat) {v : Nat} (positive : 0 < v) (bound : v ≤ n) (s : Bool) :
    [(0, s), (v, !s)] ∈ equalityStar n := by
  have id : v - 1 + 1 = v := by omega
  apply List.mem_flatMap.mpr
  exact ⟨v - 1, List.mem_range.mpr (by omega), by cases s <;> simp [id]⟩

private theorem star_vars (n : Nat) (positive : 0 < n) (v : Nat) :
    v ∈ (equalityStar n).vars ↔ v ≤ n := by
  constructor
  · intro occurs
    obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp occurs
    obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp hc
    have bound := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl <;> simp at lit <;> omega
  · intro bound
    by_cases center : v = 0
    · subst v
      exact CNF.mem_vars.mpr ⟨_, star_row n (v := 1) (by decide) (by omega) true, true, by simp⟩
    · exact CNF.mem_vars.mpr ⟨_, star_row n (v := v) (by omega) bound false, true, by simp⟩

private theorem rail_eq {v w : Nat} {s t : Bool} : rail (v, s) = rail (w, t) ↔ v = w ∧ s = t := by
  cases s <;> cases t <;> simp [rail, original, complement] <;> omega

private def uniform (n : Nat) (s : Bool) : Finset Nat :=
  (Finset.range (n + 1)).image (fun v => rail (v, s))

private theorem mem_uniform (n v : Nat) (s t : Bool) :
    rail (v, t) ∈ uniform n s ↔ v ≤ n ∧ t = s := by
  constructor
  · intro marked
    obtain ⟨w, hw, same⟩ := Finset.mem_image.mp marked
    obtain ⟨rfl, signs⟩ := rail_eq.mp same
    exact ⟨by have bound := Finset.mem_range.mp hw; omega, signs.symm⟩
  · rintro ⟨bound, rfl⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (by omega), rfl⟩

private theorem uniform_subset (n : Nat) (positive : 0 < n) (s : Bool) :
    uniform n s ⊆ allMarks (equalityStar n) := by
  intro p member
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp member
  exact mem_allMarks.mpr ⟨v, (star_vars n positive v).mpr (by have bound := Finset.mem_range.mp hv; omega), s, rfl⟩

private theorem uniform_fixed (n : Nat) (s : Bool) :
    (probeRound (equalityStar n) (uniform n s)).1 = uniform n s := by
  let f := equalityStar n
  let marks := uniform n s
  have safe : Autarky (relaxedAutarky f) marks (fun _ => true) := by
    apply (relaxed_safe_iff f marks).mpr
    intro c hc _ _ _ _
    obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp hc
    have bound := List.mem_range.mp hi
    have zero : rail (0, s) ∈ marks := (mem_uniform n 0 s s).mpr ⟨by omega, rfl⟩
    have leaf : rail (i + 1, s) ∈ marks := (mem_uniform n (i + 1) s s).mpr ⟨by omega, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl
    · cases s
      · exact ⟨(i + 1, false), by simp, leaf⟩
      · exact ⟨(0, true), by simp, zero⟩
    · cases s
      · exact ⟨(0, false), by simp, zero⟩
      · exact ⟨(i + 1, true), by simp, leaf⟩
  have closed : close f marks = marks :=
    Finset.Subset.antisymm (close_subset _ _) (close_greatest safe (Finset.Subset.refl _))
  apply fixed_of_supported f marks closed
  intro v active t
  have pair := (mem_conflicts.mp active).2
  have pos := ((mem_uniform n v s true).mp pair.1).2
  have neg := ((mem_uniform n v s false).mp pair.2).2
  exact ((by decide : true ≠ false) (pos.trans neg.symm)).elim

private theorem fixed_binary_absence {f : CNF Nat} {allowed : Finset Nat}
    (stable : (probeRound f allowed).1 = allowed) {c : Clause Nat} (row : c ∈ f)
    {v w : Nat} (s : Bool) (touch : (v, !s) ∈ c)
    (only : ∀ l ∈ c, l = (v, !s) ∨ l = (w, s))
    (missing : rail (w, s) ∉ allowed) : rail (v, s) ∉ allowed := by
  apply fixed_excludes f allowed stable (CNF.mem_vars.mpr ⟨c, row, !s, touch⟩) s
  intro present
  obtain ⟨l, hl, support⟩ := (relaxed_safe_iff _ _).mp (close_safe f _) c row (v, !s) touch s present
  have inside := Finset.mem_erase.mp (close_subset f _ support)
  rcases only l hl with rfl | rfl
  · exact inside.1 rfl
  · exact missing inside.2

private theorem absent_everywhere (n : Nat) (allowed : Finset Nat)
    (stable : (probeRound (equalityStar n) allowed).1 = allowed)
    {v : Nat} (bound : v ≤ n) (s : Bool) (absent : rail (v, s) ∉ allowed) :
    ∀ w ≤ n, rail (w, s) ∉ allowed := by
  have center : rail (0, s) ∉ allowed := by
    by_cases zero : v = 0
    · simpa [zero] using absent
    · have row := star_row n (v := v) (by omega) bound (!s)
      have shape : [(0, !s), (v, s)] ∈ equalityStar n := by simpa using row
      exact fixed_binary_absence stable shape s (by simp) (fun l hl => by simpa using hl) absent
  intro w hw
  by_cases zero : w = 0
  · simpa [zero] using center
  · have row := star_row n (v := w) (by omega) hw s
    exact fixed_binary_absence stable row s (by simp)
      (fun l hl => by simpa [or_comm] using hl) center

private theorem prepared_root (n : Nat) (positive : 0 < n) :
    prepare (equalityStar n) (allMarks (equalityStar n)) = allMarks (equalityStar n) := by
  apply Finset.Subset.antisymm (prepare_subset _ _)
  intro p hp
  obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp hp
  exact prepare_greatest _ (uniform_fixed n s) (uniform_subset n positive s)
    ((mem_uniform n v s s).mpr ⟨(star_vars n positive v).mp occurs, rfl⟩)

private theorem prepared_deletion_below (n : Nat) (positive : 0 < n) (allowed : Finset Nat)
    (stable : (probeRound (equalityStar n) allowed).1 = allowed) (sub : allowed ⊆ allMarks (equalityStar n))
    {v : Nat} (bound : v ≤ n) (s : Bool) (miss : rail (v, !s) ∉ allowed) : allowed ⊆ uniform n s := by
  have allAbsent := absent_everywhere n allowed stable bound (!s) miss
  intro p hp
  obtain ⟨w, occurs, t, rfl⟩ := mem_allMarks.mp (sub hp)
  have within := (star_vars n positive w).mp occurs
  have notOpposite : t ≠ !s := fun h => allAbsent w within (h ▸ hp)
  exact (mem_uniform n w s t).mpr ⟨within, by cases s <;> cases t <;> simp_all⟩

private theorem prepared_deletion (n : Nat) (positive : 0 < n) {v : Nat} (bound : v ≤ n) (s : Bool) :
    prepare (equalityStar n) ((allMarks (equalityStar n)).erase (rail (v, !s))) = uniform n s := by
  let f := equalityStar n
  let input := (allMarks f).erase (rail (v, !s))
  have below : prepare f input ⊆ input := prepare_subset f input
  apply Finset.Subset.antisymm
  · exact prepared_deletion_below n positive _ (prepare_fixed f input)
      (below.trans (Finset.erase_subset _ _)) bound s
      (fun hit => (Finset.mem_erase.mp (below hit)).1 rfl)
  · apply prepare_greatest f (uniform_fixed n s)
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_erase.mpr ⟨?_, uniform_subset n positive s hp⟩
    intro same
    have sign := (rail_eq.mp same).2
    cases s <;> simp at sign

theorem equalityStar_signatureRank (n : Nat) (positive : 0 < n) :
    signatureRank (equalityStar n) (prepare (equalityStar n) (allMarks (equalityStar n))) = 1 := by
  let f := equalityStar n
  let allowed := allMarks f
  let pair : Finset (Finset Nat) := {uniform n false, uniform n true}
  have matchPair (v : Nat) (used : v ∈ conflicts f allowed) : splitSignature f allowed v = pair := by
    have bound := (star_vars n positive v).mp (mem_conflicts.mp used).1
    change {prepare f (allowed.erase (rail (v, !false))), prepare f (allowed.erase (rail (v, !true)))} = pair
    rw [prepared_deletion n positive bound false, prepared_deletion n positive bound true]
  have exactSet : (conflicts f allowed).image (splitSignature f allowed) = {pair} := by
    ext p
    constructor
    · intro used
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp used
      exact Finset.mem_singleton.mpr (matchPair v hv)
    · intro used
      have zero := (star_vars n positive 0).mpr (by omega)
      have active : 0 ∈ conflicts f allowed := mem_conflicts.mpr
        ⟨zero, mem_allMarks.mpr ⟨0, zero, true, rfl⟩, mem_allMarks.mpr ⟨0, zero, false, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨0, active, (matchPair 0 active).trans (Finset.mem_singleton.mp used).symm⟩
  rw [prepared_root n positive]
  change ((conflicts f allowed).image (splitSignature f allowed)).card = 1
  rw [exactSet, Finset.card_singleton]

theorem equalityStar_trace_linear (n fuel : Nat) (positive : 0 < n) :
    (callTrace (componentStep (equalityStar n)) fuel []
      [prepare (equalityStar n) (allMarks (equalityStar n))]).length ≤ 8 * n + 6 := by
  let f := equalityStar n
  let root := prepare f (allMarks f)
  have places : allMarks f ⊆ Finset.range (2 * n + 4) := by
    intro p hp
    obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp hp
    have bound := (star_vars n positive v).mp occurs
    apply Finset.mem_range.mpr
    cases s <;> simp [rail, original, complement] <;> omega
  have size : root.card ≤ 2 * (n + 1) := by
    have withoutZero : allMarks f ⊆ ((Finset.range (2 * n + 4)).erase 0).erase 1 := by
      intro p hp
      obtain ⟨v, occurs, s, rfl⟩ := mem_allMarks.mp hp
      have bounded := places (mem_allMarks.mpr ⟨v, occurs, s, rfl⟩)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, bounded⟩⟩ <;>
        cases s <;> simp [rail, original, complement]
    have counted := Finset.card_le_card withoutZero
    have zero : (0 : Nat) ∈ Finset.range (2 * n + 4) := Finset.mem_range.mpr (by omega)
    have one : (1 : Nat) ∈ (Finset.range (2 * n + 4)).erase 0 := by simp
    rw [Finset.card_erase_of_mem one, Finset.card_erase_of_mem zero, Finset.card_range] at counted
    exact (Finset.card_le_card (prepare_subset f _)).trans (by omega)
  have bound := componentTrace_le_signaturePotential f fuel root
  rw [signaturePotential_formula, show signatureRank f root = 1 from equalityStar_signatureRank n positive] at bound
  change (callTrace (componentStep f) fuel [] [root]).length ≤ _
  omega

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.equalityStar_signatureRank
#print axioms AutarkyConflictSearch.equalityStar_trace_linear
