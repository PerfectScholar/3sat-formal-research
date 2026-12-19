import GuardedCoreIteration

/-! The interface check applies to the shared 13-clause gadget without a promise on the input. -/
namespace GuardedCoreProjection

open Cslib.Logic.PL SupportBlindRecovery SupportBlindReduction DistinctSupportPins

variable {V : Type} [DecidableEq V]

private abbrev gadget (f : CNF V) : CNF (Labels f.length V) := pins.relabel pad

omit [DecidableEq V] in
private theorem pad_injective (f : CNF V) : Function.Injective (pad (m := f.length) (V := V)) := by
  intro u v h
  simpa [pad] using h

private theorem gadget_scope (f : CNF V) : (gadget f).vars.dedup.length = 7 := by
  change (pins.relabel (pad (m := f.length) (V := V))).vars.dedup.length = 7
  rw [CNF.vars_relabel, List.dedup_map_of_injective (pad_injective f), List.length_map]
  decide

omit [DecidableEq V] in
private theorem pad_wire (f : CNF V) (t : Fin 8) (s : Bool) (c : Clause (Labels f.length V))
    (present : c ∈ wires f) (lit : (pad t, s) ∈ c) : t = 3 ∨ t = 4 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp present
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  cases hslot : slot f i j with
  | none =>
    rw [hslot] at hj
    obtain rfl := List.mem_singleton.mp hj
    simp [pad, copy] at lit
    tauto
  | some l =>
    rw [hslot, linksAt] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp [pad, copy, source] at lit
      exact Or.inl lit.1
    · simp [pad, copy, source] at lit
      exact Or.inr lit.1

private theorem shared_pad (f : CNF V) (v : Labels f.length V)
    (mem : v ∈ interface (gadget f) (remainder (encoded f))) :
    v = pad 3 ∨ v = pad 4 := by
  obtain ⟨inside, outside⟩ := (mem_interface _ _ _).mp mem
  have relabelVars : (gadget f).vars = pins.vars.map pad := CNF.vars_relabel _ _
  rw [relabelVars] at inside
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp inside
  obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp outside
  obtain ⟨inEncoded, rejected⟩ := List.mem_filter.mp hc
  have notGadget : c ∉ gadget f := by
    intro row
    have found : c ∈ findPins (encoded f) := by rw [findPins_encoded]; exact row
    have allowed := (List.mem_filter.mp found).2
    simp [allowed] at rejected
  rcases List.mem_append.mp inEncoded with constructed | pinned
  · rcases List.mem_append.mp constructed with mainRow | wireRow
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp mainRow
      simp [buildMain, pad, copy] at lit
    · rcases pad_wire f t s c wireRow lit with rfl | rfl <;> simp
  · exact (notGadget pinned).elim

omit [DecidableEq V] in
private theorem gadget_satisfiable (f : CNF V) : (gadget f).Satisfiable :=
  (CNF.satisfiable_relabel (pad_injective f) pins).mpr ⟨pinWitness, witness_holds⟩

theorem gadget_check (f : CNF V) :
    rectangular (modelTable (gadget f)) (interface (gadget f) (remainder (encoded f))) = true := by
  apply check_of_fixed_interface _ _ (fun _ hv => ((mem_interface _ _ _).mp hv).1)
    (gadget_satisfiable f) (fun _ => false)
  intro a hh v shared
  have hv : pins.eval (a ∘ pad) = true := by simpa [gadget] using hh
  have forced := pins_force (a ∘ pad) hv
  rcases shared_pad f v shared with rfl | rfl
  · exact forced.1
  · exact forced.2.1

theorem remove_shared_gadget (f : CNF V) :
    (attempt 7 (encoded f)).length + 13 ≤ (encoded f).length := by
  have test := gadget_check f
  have nonempty : (modelTable (gadget f)).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (table_empty_iff _).mp (List.isEmpty_iff.mp yes) (gadget_satisfiable f)
  have selected : (findPins (encoded f)).length = 13 := by
    rw [findPins_encoded]
    simp [CNF.relabel, pins_length]
  have counts := split_size (encoded f)
  have cap : (gadget f).vars.dedup.length ≤ 7 := (gadget_scope f).le
  have out : attempt 7 (encoded f) =
      (remainder (encoded f)).restrictBy
        (assignments (modelTable (gadget f)) (interface (gadget f) (remainder (encoded f)))) := by
    rw [attempt, findPins_encoded]
    change (proposal 7 (gadget f) (remainder (encoded f))).getD _ = _
    simp [proposal, cap, nonempty, test]
  rw [out]
  have leLength := CNF.length_restrictBy_le (remainder (encoded f))
    (assignments (modelTable (gadget f)) (interface (gadget f) (remainder (encoded f))))
  omega

private def earlierFailure : CNF (Fin 8) := excluded :: pins

theorem earlier_failure_remains_unsat : attempt 7 earlierFailure = [[]] := by
  decide

theorem shared_corr_rejected : rectangular (modelTable pins) [2, 6] = false := by
  decide

/-- The four fixed coordinates, one opposite pair, and one implication retain every model. -/
def gadgetTwoCNF : CNF (Fin 8) :=
  [[(1, false)], [(3, false)], [(4, false)], [(5, false)],
   [(6, true), (7, true)], [(6, false), (7, false)], [(7, false), (2, true)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem gadget_two_exhaustive :
    ((LocalWitnessRepair.samples (List.finRange 8)).all fun a =>
      gadgetTwoCNF.eval a == pins.eval a) = true := by
  decide

theorem gadget_two_exact (a : Fin 8 → Bool) : gadgetTwoCNF.eval a = pins.eval a := by
  obtain ⟨b, hb, agrees⟩ := LocalWitnessRepair.samples_complete (List.finRange 8) a
  have same : b = a := funext fun v => agrees v (List.mem_finRange v)
  exact same ▸ beq_iff_eq.mp (List.all_eq_true.mp gadget_two_exhaustive b hb)

omit [DecidableEq V] in
theorem gadget_two_context (relabel : Fin 8 → V) (h : CNF V) (a : V → Bool) :
    (gadgetTwoCNF.relabel relabel ++ h).eval a = (pins.relabel relabel ++ h).eval a := by
  simp [gadget_two_exact]

theorem gadget_two_width (c : Clause (Fin 8)) (present : c ∈ gadgetTwoCNF) : c.length ≤ 2 := by
  simp only [gadgetTwoCNF, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def bits (mask : Nat) (v : Fin 8) : Bool := mask.testBit v.val

private def rejected (i : Fin 7) : Fin 8 → Bool :=
  bits ([66, 72, 80, 96, 128, 4, 196].get (Fin.cast (by decide) i))

private def between (i j : Fin 7) : Fin 8 → Bool :=
  bits (if 4 ≤ i.val ∧ 4 ≤ j.val then 132 else 64)

private theorem rejected_fails (i : Fin 7) : pins.eval (rejected i) = false := by
  have test : ((List.finRange 7).all fun x => !pins.eval (rejected x)) = true := by decide
  have found := List.all_eq_true.mp test i (List.mem_finRange i)
  simpa using found

private theorem between_model (i j : Fin 7) (different : i ≠ j) :
    pins.eval (between i j) = true ∧
    ∀ v, between i j v = rejected i v ∨ between i j v = rejected j v := by
  have test : ((List.finRange 7).all fun x => (List.finRange 7).all fun y =>
      decide (x = y) || (pins.eval (between x y) &&
        (List.finRange 8).all fun v => (between x y v == rejected x v) ||
          (between x y v == rejected y v))) = true := by decide
  have row := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_finRange i))
    j (List.mem_finRange j)
  simp only [different, decide_false, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at row
  exact ⟨row.1, fun v => row.2 v (List.mem_finRange v)⟩

/-- Seven clauses are necessary for exact evaluation on the same variable set, at any width. -/
theorem gadget_clause_lower_bound (f : CNF (Fin 8))
    (represents : ∀ a, f.eval a = pins.eval a) : 7 ≤ f.length := by
  classical
  have findRejection (i : Fin 7) : ∃ p : Fin f.length, (f.get p).eval (rejected i) = false := by
    by_contra missing
    have model : f.eval (rejected i) = true := (CNF.eval_eq_true_iff _ _).mpr (by
      intro c present
      obtain ⟨p, rfl⟩ := List.mem_iff_get.mp present
      cases h : (f.get p).eval (rejected i)
      · exact (missing ⟨p, h⟩).elim
      · rfl)
    rw [represents, rejected_fails] at model
    contradiction
  let selected (i : Fin 7) := Classical.choose (findRejection i)
  have rejectsI (i : Fin 7) : (f.get (selected i)).eval (rejected i) = false :=
    Classical.choose_spec (findRejection i)
  have injective : Function.Injective selected := by
    intro i j share
    by_contra different
    obtain ⟨satisfies, betweenValues⟩ := between_model i j different
    have model : f.eval (between i j) = true := (represents _).trans satisfies
    let c := f.get (selected i)
    have trueClause : c.eval (between i j) = true :=
      (CNF.eval_eq_true_iff _ _).mp model c (List.get_mem _ _)
    obtain ⟨l, present, sign⟩ := (Clause.eval_eq_true_iff _ _).mp trueClause
    rcases betweenValues l.1 with left | right
    · have yes := (Clause.eval_eq_true_iff (rejected i) c).mpr ⟨l, present, left.symm.trans sign⟩
      rw [show c.eval (rejected i) = false from rejectsI i] at yes
      contradiction
    · have yes := (Clause.eval_eq_true_iff (rejected j) c).mpr ⟨l, present, right.symm.trans sign⟩
      have no : c.eval (rejected j) = false := by simpa only [c, share] using rejectsI j
      rw [no] at yes
      contradiction
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective selected injective

end GuardedCoreProjection

#print axioms GuardedCoreProjection.gadget_check
#print axioms GuardedCoreProjection.remove_shared_gadget
#print axioms GuardedCoreProjection.earlier_failure_remains_unsat
#print axioms GuardedCoreProjection.shared_corr_rejected
#print axioms GuardedCoreProjection.gadget_two_exact
#print axioms GuardedCoreProjection.gadget_two_context
#print axioms GuardedCoreProjection.gadget_clause_lower_bound
