import AnchorCoreReduction

/-! The co-occurrence scan can recover the guard after unrelated clauses inflate degrees. -/
namespace AnchorCoreReduction

open Cslib.Logic.PL GuardedCoreProjection SupportBlindRecovery SupportBlindReduction DistinctSupportPins

variable {V : Type} [DecidableEq V]

private abbrev block (f : CNF V) : CNF (Labels f.length V) := pins.relabel pad
private abbrev pair (f : CNF V) : Labels f.length V × Labels f.length V := (pad 6, pad 7)

omit [DecidableEq V] in
private theorem padInj (f : CNF V) : Function.Injective (pad (m := f.length) (V := V)) := by
  intro i j e
  simpa [pad] using e

private theorem block_hit (f : CNF V) (c : Clause (Labels f.length V)) (hc : c ∈ block f) :
    hit (pair f) c = true := by
  obtain ⟨cameFrom, present, rfl⟩ := List.mem_map.mp hc
  have each : (pins.all (hit (6, 7))) = true := by decide
  have marked := List.all_eq_true.mp each cameFrom present
  have commutes (i : Fin 8) :
      touches (pad i : Labels f.length V) (cameFrom.relabel pad) = touches i cameFrom := by
    simp [touches, Clause.relabel, List.any_map, Function.comp_def, (padInj f).eq_iff]
  simpa only [hit, commutes] using marked

private theorem main_miss (f : CNF V) (c : Clause (Labels f.length V)) (hc : c ∈ main f) :
    hit (pair f) c = false := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  simp [hit, touches, buildMain, copy, pad]

private theorem wires_miss (f : CNF V) (c : Clause (Labels f.length V)) (hc : c ∈ wires f) :
    hit (pair f) c = false := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  cases h : slot f i j with
  | none =>
    rw [h] at hj
    obtain rfl := List.mem_singleton.mp hj
    simp [hit, touches, copy, pad]
  | some l =>
    rw [h, linksAt] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [hit, touches, copy, pad, source]

private theorem core_clean (f : CNF V) : core (encoded f) (pair f) = block f := by
  have dropMain : (main f).filter (hit (pair f)) = [] := List.filter_eq_nil_iff.mpr (by
    intro c hc
    simp [main_miss f c hc])
  have dropWires : (wires f).filter (hit (pair f)) = [] := List.filter_eq_nil_iff.mpr (by
    intro c hc
    simp [wires_miss f c hc])
  have keepBlock : (block f).filter (hit (pair f)) = block f :=
    List.filter_eq_self.mpr (block_hit f)
  change (((main f ++ wires f) ++ block f).filter (hit (pair f))) = _
  simp [List.filter_append, dropMain, dropWires, keepBlock]

private theorem outside_clean (f : CNF V) :
    outside (encoded f) (pair f) = remainder (encoded f) := by
  have selected : core (encoded f) (pair f) = findPins (encoded f) := by
    rw [core_clean, findPins_encoded]
  apply List.filter_congr
  intro c hc
  have agrees : hit (pair f) c = true ↔ active (encoded f) c = true := by
    constructor
    · intro hitTrue
      have found : c ∈ core (encoded f) (pair f) := List.mem_filter.mpr ⟨hc, hitTrue⟩
      rw [selected] at found
      exact (List.mem_filter.mp found).2
    · intro activeTrue
      have found : c ∈ findPins (encoded f) := List.mem_filter.mpr ⟨hc, activeTrue⟩
      rw [← selected] at found
      exact (List.mem_filter.mp found).2
  rw [Bool.eq_iff_iff.mpr agrees]

omit [DecidableEq V] in
private theorem pair_clean (f : CNF V) : pair f ∈ pairs (encoded f) := by
  let c : Clause (Fin 8) := [(1, false), (6, false), (7, true)]
  have hc : c ∈ pins := by decide
  have included : c.relabel pad ∈ (encoded f) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact pair_mem included (l := (pad 6, false)) (r := (pad 7, true)) (by simp [c, Clause.relabel])
    (by simp [c, Clause.relabel])

omit [DecidableEq V] in
private theorem block_vars (f : CNF V) : (block f).vars = pins.vars.map pad :=
  CNF.vars_relabel _ _

private theorem block_cap (f : CNF V) : (block f).vars.dedup.length ≤ 7 := by
  rw [block_vars, List.dedup_map_of_injective (padInj f), List.length_map]
  decide

private theorem no_hit_extra (f : CNF V) (extra : CNF (Labels f.length V))
    (disjoint : ∀ v ∈ extra.vars, v ∉ (block f).vars)
    (c : Clause (Labels f.length V)) (hc : c ∈ extra) : hit (pair f) c = false := by
  have present (i : Fin 8) (hi : i ∈ pins.vars) :
      touches (pad i : Labels f.length V) c = false := by
    apply Bool.eq_false_iff.mpr
    intro appears
    obtain ⟨l, hl, eq⟩ := DistinctSupports.support_mem.mp ((touches_iff _ _).mp appears)
    have used : (pad i : Labels f.length V) ∈ extra.vars :=
      CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa [← eq] using hl⟩
    apply disjoint _ used
    rw [block_vars]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  simp [hit, present 6 (by decide), present 7 (by decide)]

private theorem interface_disjoint_append (g rest extra : CNF V)
    (disjoint : ∀ v ∈ extra.vars, v ∉ g.vars) :
    interface g (rest ++ extra) = interface g rest := by
  have varsAppend : (rest ++ extra).vars = rest.vars ++ extra.vars := by
    simp only [CNF.vars, List.flatten_append, List.map_append]
  unfold interface
  apply List.filter_congr
  intro v hv
  have notExtra : v ∉ extra.vars := fun h => disjoint v h (List.mem_dedup.mp hv)
  simp only [varsAppend, List.mem_append, notExtra, or_false]

private theorem proposal_of_checks (limit : Nat) (g h : CNF V)
    (cap : g.vars.dedup.length ≤ limit) (nonempty : (modelTable g).isEmpty = false)
    (passes : rectangular (modelTable g) (interface g h) = true) :
    proposal limit g h = some (h.restrictBy (assignments (modelTable g) (interface g h))) := by
  simp [proposal, cap, nonempty, passes]

/-- The appended constraints may have any shape and may touch the wires or source labels. -/
theorem padding_candidate (f : CNF V) (extra : CNF (Labels f.length V))
    (disjoint : ∀ v ∈ extra.vars, v ∉ (block f).vars) :
    ∃ p ∈ pairs (encoded f ++ extra), ∃ out,
      proposal 7 (core (encoded f ++ extra) p) (outside (encoded f ++ extra) p) = some out ∧
      out.length + 13 ≤ (encoded f ++ extra).length := by
  let input := encoded f ++ extra
  let p := pair f
  let rest := remainder (encoded f) ++ extra
  have paired : p ∈ pairs input :=
    List.mem_flatMap.mpr (by
      obtain ⟨c, hc, inRow⟩ := List.mem_flatMap.mp (pair_clean f)
      exact ⟨c, List.mem_append_left _ hc, inRow⟩)
  have noCore : extra.filter (hit p) = [] := List.filter_eq_nil_iff.mpr (by
    intro c hc
    simp [p, no_hit_extra f extra disjoint c hc])
  have allOutside : extra.filter (fun c => !hit p c) = extra := List.filter_eq_self.mpr (by
    intro c hc
    simp [p, no_hit_extra f extra disjoint c hc])
  have coreEq : core input p = block f := by
    change ((encoded f ++ extra).filter (hit p)) = _
    rw [List.filter_append, noCore, List.append_nil]
    exact core_clean f
  have outsideEq : outside input p = rest := by
    change ((encoded f ++ extra).filter fun c => !hit p c) = _
    rw [List.filter_append, allOutside]
    exact congrArg (fun xs => xs ++ extra) (outside_clean f)
  have sameInterface : interface (block f) rest = interface (block f) (remainder (encoded f)) := by
    exact interface_disjoint_append (block f) (remainder (encoded f)) extra disjoint
  have passes : rectangular (modelTable (block f)) (interface (block f) rest) = true := by
    rw [sameInterface]
    exact gadget_check f
  have nonempty : (modelTable (block f)).isEmpty = false := by
    have sat : (block f).Satisfiable :=
      (CNF.satisfiable_relabel (padInj f) _).mpr ⟨pinWitness, witness_holds⟩
    exact Bool.eq_false_iff.mpr fun empty => (table_empty_iff _).mp (List.isEmpty_iff.mp empty) sat
  let out := rest.restrictBy (assignments (modelTable (block f)) (interface (block f) rest))
  have appears : proposal 7 (core input p) (outside input p) = some out := by
    rw [coreEq, outsideEq]
    exact proposal_of_checks 7 (block f) rest (block_cap f) nonempty passes
  have sum := parts_size input p
  rw [coreEq, outsideEq] at sum
  have count : (block f).length = 13 := by simp [CNF.relabel, pins_length]
  have enough := CNF.length_restrictBy_le rest
    (assignments (modelTable (block f)) (interface (block f) rest))
  change out.length ≤ rest.length at enough
  exact ⟨p, paired, out, appears, by change out.length + 13 ≤ input.length; omega⟩

theorem padding_progress (f : CNF V) (extra : CNF (Labels f.length V))
    (disjoint : ∀ v ∈ extra.vars, v ∉ (block f).vars) :
    (step 7 (encoded f ++ extra)).length < (encoded f ++ extra).length := by
  obtain ⟨p, listed, out, works, shorter⟩ := padding_candidate f extra disjoint
  exact step_shorter_of_candidate listed works (by omega)

end AnchorCoreReduction

#print axioms AnchorCoreReduction.padding_progress
#print axioms AnchorCoreReduction.padding_candidate
