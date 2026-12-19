import AutarkyMemoSearch
import SharedResidualTrace

/-! Four-clause blocks merge after two distinct intermediate closures. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib.Logic.PL Finset

private def row (i : Nat) (s t : Bool) : Clause Nat := [(2 * i, s), (2 * i + 1, t)]

private def block (i : Nat) : CNF Nat := [row i true true, row i true false, row i false true, row i false false]

def fourBlocks (n : Nat) : CNF Nat := (List.range n).flatMap block

private theorem row_iff {n : Nat} {c : Clause Nat} :
    c ∈ fourBlocks n ↔ ∃ i < n, ∃ s t : Bool, c = row i s t := by
  rw [fourBlocks, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨i, List.mem_range.mp hi, true, true, rfl⟩
    · exact ⟨i, List.mem_range.mp hi, true, false, rfl⟩
    · exact ⟨i, List.mem_range.mp hi, false, true, rfl⟩
    · exact ⟨i, List.mem_range.mp hi, false, false, rfl⟩
  · rintro ⟨i, hi, s, t, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, by cases s <;> cases t <;> simp [block]⟩

private def tailMarks (n i : Nat) : Finset Nat :=
  (Finset.range (4 * n + 2)).filter fun p => 4 * i + 2 ≤ p

private def phaseMarks (n i : Nat) (removed : Bool) : Finset Nat :=
  (tailMarks n i).erase (rail (2 * i, removed))

private theorem mem_tail {n i p : Nat} : p ∈ tailMarks n i ↔ 4 * i + 2 ≤ p ∧ p < 4 * n + 2 := by
  simp [tailMarks, and_comm]

private theorem x_in_tail (n i j : Nat) (s : Bool) : rail (2 * j, s) ∈ tailMarks n i ↔ i ≤ j ∧ j < n := by
  rw [mem_tail]
  cases s <;> simp only [rail, ite_true, ite_false, Bool.false_eq_true, original, complement] <;> omega

private theorem y_in_tail (n i j : Nat) (s : Bool) : rail (2 * j + 1, s) ∈ tailMarks n i ↔ i ≤ j ∧ j < n := by
  rw [mem_tail]
  cases s <;> simp only [rail, ite_true, ite_false, Bool.false_eq_true, original, complement] <;> omega

private theorem tail_empty (n : Nat) : tailMarks n n = ∅ := by
  ext p
  simp [mem_tail]

private theorem block_rail (i : Nat) {p : Nat} (lo : 4 * i + 2 ≤ p) (hi : p < 4 * i + 6) :
    (∃ b : Bool, p = rail (2 * i, b)) ∨ (∃ b : Bool, p = rail (2 * i + 1, b)) := by
  have choices : p = 4 * i + 2 ∨ p = 4 * i + 3 ∨ p = 4 * i + 4 ∨ p = 4 * i + 5 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨true, by simp [rail, original]; omega⟩
  · exact Or.inl ⟨false, by simp [rail, complement]; omega⟩
  · exact Or.inr ⟨true, by simp [rail, original]; omega⟩
  · exact Or.inr ⟨false, by simp [rail, complement]; omega⟩

private theorem clause_vars (n v : Nat) : v ∈ (fourBlocks n).vars ↔ v < 2 * n := by
  constructor
  · intro used
    obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp used
    obtain ⟨i, hi, t, u, rfl⟩ := row_iff.mp hc
    have pos : v = 2 * i ∨ v = 2 * i + 1 := by
      simp [row] at lit
      tauto
    omega
  · intro below
    let i := v / 2
    have hi : i < n := by dsimp [i]; omega
    have pos : v = 2 * i ∨ v = 2 * i + 1 := by dsimp [i]; omega
    exact CNF.mem_vars.mpr ⟨row i true true, row_iff.mpr ⟨i, hi, true, true, rfl⟩, true,
      by simp [row, pos]⟩

private theorem root_marks (n : Nat) : allMarks (fourBlocks n) = tailMarks n 0 := by
  ext p
  rw [mem_allMarks, mem_tail]
  constructor
  · rintro ⟨v, used, s, rfl⟩
    have bound := (clause_vars n v).mp used
    cases s <;> simp [rail, original, complement] <;> omega
  · rintro ⟨lo, hi⟩
    let i := (p - 2) / 4
    have bound : i < n := by dsimp [i]; omega
    have loc : 4 * i + 2 ≤ p ∧ p < 4 * i + 6 := by dsimp [i]; omega
    rcases block_rail i loc.1 loc.2 with ⟨s, same⟩ | ⟨s, same⟩
    · exact ⟨2 * i, (clause_vars n _).mpr (by omega), s, same⟩
    · exact ⟨2 * i + 1, (clause_vars n _).mpr (by omega), s, same⟩

private theorem tail_safe (n i : Nat) :
    Autarky (relaxedAutarky (fourBlocks n)) (tailMarks n i) (fun _ => true) := by
  apply (relaxed_safe_iff _ _).mpr
  intro c hc l hl s touched
  obtain ⟨j, _, p, q, rfl⟩ := row_iff.mp hc
  have live : i ≤ j ∧ j < n := by
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (x_in_tail n i j s).mp touched
    · exact (y_in_tail n i j s).mp touched
  exact ⟨(2 * j, p), by simp [row], (x_in_tail n i j p).mpr live⟩

private theorem phase_safe (n i : Nat) (removed : Bool) :
    Autarky (relaxedAutarky (fourBlocks n)) (phaseMarks n i removed) (fun _ => true) := by
  apply (relaxed_safe_iff _ _).mpr
  intro c hc l hl s touched
  obtain ⟨j, _, p, q, rfl⟩ := row_iff.mp hc
  have earlier := (Finset.mem_erase.mp touched).2
  have live : i ≤ j ∧ j < n := by
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (x_in_tail n i j s).mp earlier
    · exact (y_in_tail n i j s).mp earlier
  have neq : rail (2 * j + 1, q) ≠ rail (2 * i, removed) := by
    cases q <;> cases removed <;> simp [rail, original, complement] <;> omega
  exact ⟨(2 * j + 1, q), by simp [row], Finset.mem_erase.mpr ⟨neq, (y_in_tail n i j q).mpr live⟩⟩

private theorem close_of_safe (f : CNF Nat) (eligible : Finset Nat)
    (safe : Autarky (relaxedAutarky f) eligible (fun _ => true)) : close f eligible = eligible :=
  Finset.Subset.antisymm (close_subset _ _) (close_greatest safe (fun _ h => h))

private theorem phase_child (n i : Nat) (hi : i < n) (removed sign : Bool) :
    close (fourBlocks n) ((phaseMarks n i removed).erase (rail (2 * i + 1, sign))) = tailMarks n (i + 1) := by
  let eligible := (phaseMarks n i removed).erase (rail (2 * i + 1, sign))
  let next := close (fourBlocks n) eligible
  have smaller (p : Nat) (used : p ∈ next) : p ∈ eligible := close_subset _ _ used
  apply Finset.Subset.antisymm
  · intro p hp
    have bound := mem_tail.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (smaller p hp)).2).2
    by_cases later : 4 * i + 6 ≤ p
    · exact mem_tail.mpr ⟨by omega, bound.2⟩
    · exfalso
      have cIn : row i removed sign ∈ fourBlocks n := row_iff.mpr ⟨i, hi, removed, sign, rfl⟩
      have demand := (relaxed_safe_iff _ _).mp (close_safe (fourBlocks n) eligible) _ cIn
      obtain ⟨w, hw, hit⟩ : ∃ w ∈ row i removed sign, rail w ∈ next := by
        rcases block_rail i bound.1 (by omega) with ⟨b, eq⟩ | ⟨b, eq⟩
        · exact demand (2 * i, removed) (by simp [row]) b (eq ▸ hp)
        · exact demand (2 * i + 1, sign) (by simp [row]) b (eq ▸ hp)
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (smaller _ hit)).2).1 rfl
      · exact (Finset.mem_erase.mp (smaller _ hit)).1 rfl
  · apply close_greatest (tail_safe n (i + 1))
    intro p hp
    have bound := mem_tail.mp hp
    have first : p ≠ rail (2 * i, removed) := by cases removed <;> simp [rail, original, complement] <;> omega
    have second : p ≠ rail (2 * i + 1, sign) := by cases sign <;> simp [rail, original, complement] <;> omega
    exact Finset.mem_erase.mpr ⟨second, Finset.mem_erase.mpr ⟨first, mem_tail.mpr ⟨by omega, bound.2⟩⟩⟩

private theorem range_first {α : Type} (test : Nat → Option α) (n i : Nat) (hi : i < n) {a : α}
    (here : test i = some a) (earlier : ∀ j < i, test j = none) :
    (List.range n).findSome? test = some a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append]
    by_cases h : i < n
    · simp [ih h]
    · have atEnd : i = n := by omega
      subst i
      have none : (List.range n).findSome? test = none := List.findSome?_eq_none_iff.mpr
        (fun j hj => earlier j (List.mem_range.mp hj))
      simp [none, here]

private theorem block_find (p : Nat → Bool) (j : Nat) : (block j).vars.find? p =
    if p (2 * j) then some (2 * j) else if p (2 * j + 1) then some (2 * j + 1) else none := by
  cases a : p (2 * j) <;> cases b : p (2 * j + 1) <;>
    simp [block, row, CNF.vars, a, b]

private theorem pick_first (n i : Nat) (hi : i < n) (allowed : Finset Nat) {v : Nat}
    (atBlock : (block i).vars.find? (fun j => decide (original j ∈ allowed ∧ complement j ∈ allowed)) = some v)
    (prior : ∀ j < i, original (2 * j) ∉ allowed ∧ original (2 * j + 1) ∉ allowed) :
    pickConflict (fourBlocks n) allowed = some v := by
  unfold pickConflict
  have vars : (fourBlocks n).vars = (List.range n).flatMap (fun j => (block j).vars) := by
    simp only [fourBlocks, CNF.vars, List.flatten_eq_flatMap, List.flatMap_assoc, List.map_flatMap]
  rw [vars, List.find?_flatMap]
  apply range_first _ n i hi atBlock
  intro j hj
  rw [block_find]
  simp [(prior j hj).1, (prior j hj).2]

private theorem earlier_absent (n i j : Nat) (prior : j < i) :
    original (2 * j) ∉ tailMarks n i ∧ original (2 * j + 1) ∉ tailMarks n i := by
  constructor
  · exact fun h => (Nat.not_le_of_gt prior) ((x_in_tail n i j true).mp h).1
  · exact fun h => (Nat.not_le_of_gt prior) ((y_in_tail n i j true).mp h).1

private theorem pick_tail (n i : Nat) (hi : i < n) : pickConflict (fourBlocks n) (tailMarks n i) = some (2 * i) := by
  apply pick_first n i hi _ _ (fun j h => earlier_absent n i j h)
  have x : original (2 * i) ∈ tailMarks n i := (x_in_tail n i i true).mpr ⟨le_rfl, hi⟩
  have nx : complement (2 * i) ∈ tailMarks n i := (x_in_tail n i i false).mpr ⟨le_rfl, hi⟩
  rw [block_find]
  simp [x, nx]

private theorem y_in_phase (n i : Nat) (hi : i < n) (removed t : Bool) :
    rail (2 * i + 1, t) ∈ phaseMarks n i removed := by
  apply Finset.mem_erase.mpr
  refine ⟨?_, (y_in_tail n i i t).mpr ⟨le_rfl, hi⟩⟩
  cases removed <;> cases t <;> simp [rail, original, complement] <;> omega

private theorem pick_phase (n i : Nat) (hi : i < n) (removed : Bool) :
    pickConflict (fourBlocks n) (phaseMarks n i removed) = some (2 * i + 1) := by
  refine pick_first n i hi _ ?_ ?_
  · have x : ¬ (original (2 * i) ∈ phaseMarks n i removed ∧ complement (2 * i) ∈ phaseMarks n i removed) := by
      intro both
      cases removed
      · exact (Finset.mem_erase.mp both.2).1 rfl
      · exact (Finset.mem_erase.mp both.1).1 rfl
    have y : original (2 * i + 1) ∈ phaseMarks n i removed := y_in_phase n i hi removed true
    have ny : complement (2 * i + 1) ∈ phaseMarks n i removed := y_in_phase n i hi removed false
    rw [block_find]
    simp [x, y, ny]
  · intro j hj
    obtain ⟨x, y⟩ := earlier_absent n i j hj
    exact ⟨fun h => x (Finset.mem_erase.mp h).2, fun h => y (Finset.mem_erase.mp h).2⟩

private theorem tail_step (n i : Nat) (hi : i < n) :
    memoStep (fourBlocks n) (tailMarks n i) = .branch [phaseMarks n i true, phaseMarks n i false] := by
  have nonempty : (tailMarks n i).Nonempty := ⟨_, (x_in_tail n i i true).mpr ⟨le_rfl, hi⟩⟩
  unfold memoStep
  simp only [close_of_safe _ _ (tail_safe n i), nonempty, ite_true, pick_tail n i hi]
  change Action.branch [close (fourBlocks n) (phaseMarks n i true), close (fourBlocks n) (phaseMarks n i false)] = _
  rw [close_of_safe _ _ (phase_safe n i true), close_of_safe _ _ (phase_safe n i false)]

private theorem phase_step (n i : Nat) (hi : i < n) (removed : Bool) :
    memoStep (fourBlocks n) (phaseMarks n i removed) = .branch [tailMarks n (i + 1), tailMarks n (i + 1)] := by
  have nonempty : (phaseMarks n i removed).Nonempty := ⟨_, y_in_phase n i hi removed true⟩
  unfold memoStep
  simp only [close_of_safe _ _ (phase_safe n i removed), nonempty, ite_true, pick_phase n i hi removed]
  change Action.branch [close _ ((phaseMarks n i removed).erase (rail (2 * i + 1, true))),
      close _ ((phaseMarks n i removed).erase (rail (2 * i + 1, false)))] = _
  rw [phase_child n i hi removed true, phase_child n i hi removed false]

private def blockKey (n : Nat) : Option (Fin n × Fin 3) → Finset Nat
  | none => ∅
  | some (i, phase) => if phase.val = 0 then tailMarks n i.val else phaseMarks n i.val (decide (phase.val = 1))

private noncomputable def blockPool (n : Nat) : List (Finset Nat) :=
  (Finset.univ : Finset (Option (Fin n × Fin 3))).toList.map (blockKey n)

private theorem blockPool_mem (n : Nat) (key : Option (Fin n × Fin 3)) : blockKey n key ∈ blockPool n :=
  List.mem_map.mpr ⟨key, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

private theorem phase_in_pool (n i : Nat) (hi : i < n) (s : Bool) : phaseMarks n i s ∈ blockPool n := by
  cases s
  · exact blockPool_mem n (some (⟨i, hi⟩, 2))
  · exact blockPool_mem n (some (⟨i, hi⟩, 1))

private theorem tail_in_pool (n i : Nat) (hi : i ≤ n) : tailMarks n i ∈ blockPool n := by
  by_cases live : i < n
  · exact blockPool_mem n (some (⟨i, live⟩, 0))
  · have same : i = n := by omega
    rw [same, tail_empty]
    exact blockPool_mem n none

private theorem pool_closed (n : Nat) : ∀ q ∈ blockPool n, ∀ children,
    memoStep (fourBlocks n) q = .branch children → children ⊆ blockPool n := by
  intro q used children step
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp used
  cases slot with
  | none =>
    have empty : close (fourBlocks n) ∅ = ∅ :=
      Finset.Subset.antisymm (close_subset _ _) (by simp)
    change memoStep (fourBlocks n) ∅ = .branch children at step
    simp [memoStep, empty] at step
  | some pair =>
    obtain ⟨i, phase⟩ := pair
    by_cases first : phase.val = 0
    · simp only [blockKey, first, ite_true, tail_step n i.val i.isLt] at step
      cases step
      intro p present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl <;> apply phase_in_pool _ _ i.isLt
    · simp only [blockKey, first, ite_false, phase_step n i.val i.isLt] at step
      cases step
      intro p present
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at present
      subst p
      exact tail_in_pool n _ i.isLt

private theorem pool_length (n : Nat) : (blockPool n).length = 3 * n + 1 := by
  simp [blockPool, Nat.mul_comm, Nat.add_comm]

private theorem blocks_infeasible (n : Nat) : ¬ Feasible (fourBlocks n) (allMarks (fourBlocks n)) := by
  intro yes
  obtain ⟨selected, sub, ⟨p, used⟩, safe, consistent⟩ := yes
  obtain ⟨v, hv, s, rfl⟩ := mem_allMarks.mp (sub used)
  let i := v / 2
  have hi : i < n := by have bound := (clause_vars n v).mp hv; dsimp [i]; omega
  have loc : v = 2 * i ∨ v = 2 * i + 1 := by dsimp [i]; omega
  have missing (j : Nat) (occurs : j ∈ (fourBlocks n).vars) : ∃ t : Bool, rail (j, t) ∉ selected := by
    by_cases pos : original j ∈ selected
    · exact ⟨false, fun neg => consistent j occurs ⟨pos, neg⟩⟩
    · exact ⟨true, pos⟩
  obtain ⟨a, ha⟩ := missing (2 * i) ((clause_vars n _).mpr (by omega))
  obtain ⟨b, hb⟩ := missing (2 * i + 1) ((clause_vars n _).mpr (by omega))
  have demand := (relaxed_safe_iff _ _).mp safe _ (row_iff.mpr ⟨i, hi, a, b, rfl⟩ : row i a b ∈ fourBlocks n)
  obtain ⟨w, hw, picked⟩ : ∃ w ∈ row i a b, rail w ∈ selected := by
    rcases loc with atX | atY
    · exact demand (2 * i, a) (by simp [row]) s (atX ▸ used)
    · exact demand (2 * i + 1, b) (by simp [row]) s (atY ▸ used)
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ha picked
  · exact hb picked

theorem fourBlocks_rejected (n : Nat) :
    explore (memoStep (fourBlocks n)) (3 * n + 1) [] [tailMarks n 0] = some false := by
  have root : close (fourBlocks n) (allMarks (fourBlocks n)) = tailMarks n 0 :=
    (congrArg (close (fourBlocks n)) (root_marks n)).trans (close_of_safe _ _ (tail_safe n 0))
  obtain ⟨answer, ran, correct⟩ := memoSolveWithPool (fourBlocks n) (allMarks (fourBlocks n))
    (blockPool n) (by rw [root]; exact tail_in_pool n 0 (by omega)) (pool_closed n)
    (3 * n + 1) (by rw [pool_length])
  have value : answer = false := by
    cases answer
    · rfl
    · exact (blocks_infeasible n (correct.mp rfl)).elim
  simpa only [root, value] using ran

private theorem reached_tail (n i : Nat) (bound : i ≤ n) :
    Reached (memoStep (fourBlocks n)) (tailMarks n 0) (tailMarks n i) := by
  induction i with
  | zero => exact .initial
  | succ i ih =>
    have live : i < n := by omega
    have entered : Reached (memoStep (fourBlocks n)) (tailMarks n 0) (phaseMarks n i true) :=
      .child (ih (by omega)) (tail_step n i live) (by simp)
    exact .child entered (phase_step n i live true) (by simp)

private theorem key_reached (n : Nat) (slot : Option (Fin n × Fin 3)) :
    Reached (memoStep (fourBlocks n)) (tailMarks n 0) (blockKey n slot) := by
  cases slot with
  | none =>
    change Reached _ _ ∅
    rw [← tail_empty n]
    exact reached_tail n n le_rfl
  | some pair =>
    obtain ⟨i, phase⟩ := pair
    have base := reached_tail n i.val i.isLt.le
    by_cases first : phase.val = 0
    · simpa only [blockKey, first, ite_true] using base
    · simp only [blockKey, first, ite_false]
      apply Reached.child base (tail_step n i.val i.isLt)
      by_cases second : phase.val = 1 <;> simp [second]

private theorem key_has_y (n : Nat) (i : Fin n) (phase : Fin 3) (j : Nat) :
    rail (2 * j + 1, true) ∈ blockKey n (some (i, phase)) ↔ i.val ≤ j ∧ j < n := by
  by_cases first : phase.val = 0
  · simp only [blockKey, first, ite_true, y_in_tail]
  · simp only [blockKey, first, ite_false, phaseMarks, Finset.mem_erase, y_in_tail]
    have neq : rail (2 * j + 1, true) ≠ rail (2 * i.val, decide (phase.val = 1)) := by
      by_cases h : phase.val = 1 <;> simp [rail, h, original, complement] <;> omega
    simp [neq]

private theorem key_has_x (n : Nat) (i : Fin n) (phase : Fin 3) (s : Bool) :
    rail (2 * i.val, s) ∈ blockKey n (some (i, phase)) ↔ phase.val ≠ (if s then 1 else 2) := by
  fin_cases phase <;> cases s <;>
    simp [blockKey, phaseMarks, rail, original, complement, mem_tail] <;> omega

private theorem keys_injective (n : Nat) : Function.Injective (blockKey n) := by
  intro a b equal
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      obtain ⟨j, phase⟩ := b
      have mark := (key_has_y n j phase j.val).mpr ⟨le_rfl, j.isLt⟩
      rw [← equal] at mark
      exact (Finset.notMem_empty _ mark).elim
  | some a =>
    obtain ⟨i, phase⟩ := a
    cases b with
    | none =>
      have mark := (key_has_y n i phase i.val).mpr ⟨le_rfl, i.isLt⟩
      rw [equal] at mark
      exact (Finset.notMem_empty _ mark).elim
    | some b =>
      obtain ⟨j, target⟩ := b
      have yI := (key_has_y n i phase i.val).mpr ⟨le_rfl, i.isLt⟩
      have yJ := (key_has_y n j target j.val).mpr ⟨le_rfl, j.isLt⟩
      rw [equal] at yI
      rw [← equal] at yJ
      have same : i = j := Fin.ext (Nat.le_antisymm ((key_has_y n i phase j.val).mp yJ).1
        ((key_has_y n j target i.val).mp yI).1)
      subst j
      have pos : (phase.val ≠ 1) ↔ (target.val ≠ 1) := by
        simpa only [Bool.true_eq, ite_true] using
          ((key_has_x n i phase true).symm.trans ((by rw [equal]) :
            rail (2 * i.val, true) ∈ blockKey n (some (i, phase)) ↔
            rail (2 * i.val, true) ∈ blockKey n (some (i, target)))).trans (key_has_x n i target true)
      have neg : (phase.val ≠ 2) ↔ (target.val ≠ 2) := by
        simpa only [Bool.false_eq_true, ite_false] using
          ((key_has_x n i phase false).symm.trans ((by rw [equal]) :
            rail (2 * i.val, false) ∈ blockKey n (some (i, phase)) ↔
            rail (2 * i.val, false) ∈ blockKey n (some (i, target)))).trans (key_has_x n i target false)
      have samePhase : phase = target := by
        apply Fin.ext
        have p := phase.isLt
        have t := target.isLt
        omega
      rw [samePhase]

theorem fourBlocks_trace_nodes (n : Nat) :
    (callTrace (memoStep (fourBlocks n)) (3 * n + 1) [] [tailMarks n 0]).length = 3 * n + 1 := by
  let trace := callTrace (memoStep (fourBlocks n)) (3 * n + 1) [] [tailMarks n 0]
  have upper := (traceHasNoRepeatedCalls (tailMarks n 0) (blockPool n)
    (tail_in_pool n 0 (by omega)) (pool_closed n) (3 * n + 1)).2
  rw [pool_length] at upper
  let seen (slot : Option (Fin n × Fin 3)) : ↑trace.toFinset :=
    ⟨blockKey n slot, List.mem_toFinset.mpr (reached_mem_rejected (fourBlocks_rejected n) (key_reached n slot))⟩
  have unique : Function.Injective seen := fun _ _ same => keys_injective n (congrArg Subtype.val same)
  have bound : Fintype.card (↑trace.toFinset) ≤ trace.length := by
    rw [Fintype.card_coe]
    exact List.toFinset_card_le trace
  have lower : 3 * n + 1 ≤ trace.length := by
    simpa [Nat.mul_comm, Nat.add_comm] using (Fintype.card_le_of_injective seen unique).trans bound
  exact Nat.le_antisymm upper lower

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.fourBlocks_trace_nodes
