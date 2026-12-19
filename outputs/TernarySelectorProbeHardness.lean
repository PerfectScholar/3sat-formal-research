import TernarySelectorWitnesses

/-! A ternary formula with full original affine hull and a SAT-dependent selector equality. -/

namespace TernarySelectorProbeHardness

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source sourceCNF decode)
open BooleanWitnessCircuitCNF (asBit)
open Cslib.Logic.PL
open TernarySelectorHull

variable {V : Type} {m : Nat}

abbrev Variable (V : Type) (m : Nat) := V ⊕ (Fin 3 ⊕ (Fin m × Fin 2))
abbrev Row (m : Nat) := Fin 2 ⊕ (Fin m × Fin 3)

def monitor : Row m := .inl 0

private abbrev aVar : Variable V m := .inr (.inl 0)
private abbrev bVar : Variable V m := .inr (.inl 1)
private abbrev cVar : Variable V m := .inr (.inl 2)
private abbrev aux (c : Fin m) (i : Fin 2) : Variable V m := .inr (.inr (c, i))

private def three {X : Type} (a b c : X) (i : Fin 3) : X :=
  if i = 0 then a else if i = 1 then b else c

private def inputAtom (f : Source V m) (c : Fin m) (i : Fin 3) : Literal (Variable V m) :=
  (.inl (f c i).1, (f c i).2)

def clause (f : Source V m) : Row m → Fin 3 → Literal (Variable V m)
  | .inl i =>
      if i = 0 then three (aVar, true) (bVar, true) (cVar, true)
      else three (aVar, false) (cVar, false) (bVar, true)
  | .inr (c, i) =>
      if i = 0 then three (aVar, false) (bVar, false) (aux c 0, true)
      else if i = 1 then three (aux c 0, false) (inputAtom f c 0) (aux c 1, true)
      else three (aux c 1, false) (inputAtom f c 1) (inputAtom f c 2)

def literals (f : Source V m) : Literals (Variable V m) (Row m) :=
  fun c i => literalMap (clause f c i)

def encodedCNF (f : Source V m) : CNF (Variable V m) :=
  let row r := [clause f r 0, clause f r 1, clause f r 2]
  (List.finRange 2).map (fun i => row (.inl i)) ++
    (List.finRange m).flatMap fun c => (List.finRange 3).map (fun i => row (.inr (c, i)))

theorem encoded_count (f : Source V m) : (encodedCNF f).length = 2 + 3 * m := by
  simp [encodedCNF, List.length_flatMap, Nat.mul_comm]

theorem variable_count [Fintype V] :
    Fintype.card (Variable V m) = Fintype.card V + (3 + 2 * m) := by
  simp [Variable, Nat.mul_comm]

private def sourceLit (f : Source V m) (x : Bits V) (c : Fin m) (i : Fin 3) : Prop :=
  Literal.eval (decode x) (f c i) = true

private theorem pos (x : Bits V) (v : V) :
    literalMap (v, true) x = 1 ↔ x v = 1 := by
  simp [literalMap_one_iff, Literal.eval, decode]

private theorem neg (x : Bits V) (v : V) :
    literalMap (v, false) x = 1 ↔ x v = 0 := by
  rw [literalMap_one_iff]
  rcases AffinePivotDefect.bit_cases (x v) with zero | one <;> simp [Literal.eval, decode, *]

private theorem embedded (f : Source V m) (x : Bits (Variable V m)) (c : Fin m) (i : Fin 3) :
    literalMap (inputAtom f c i) x = 1 ↔ sourceLit f (x ∘ Sum.inl) c i := by
  simp [literalMap_one_iff, Literal.eval, decode, inputAtom, sourceLit]

private theorem three_slots (p : Fin 3 → Prop) :
    (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem encoded_eval (f : Source V m) (x : Bits (Variable V m)) :
    (encodedCNF f).eval (decode x) = true ↔ x ∈ original (literals f) := by
  have rowEval (row : Row m) :
      Clause.eval (decode x) [clause f row 0, clause f row 1, clause f row 2] = true ↔
        ∃ i, literals f row i x = 1 := by
    rw [three_slots]
    simp [Clause.eval, literals, literalMap_one_iff, Bool.or_eq_true]
  change _ ↔ ∀ row, ∃ i, literals f row i x = 1
  simp only [encodedCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, List.mem_finRange, true_implies, rowEval]
  constructor
  · rintro ⟨first, rest⟩ (i | ⟨c, j⟩)
    · exact first i
    · exact rest c j
  · exact fun h => ⟨fun row => h (.inl row), fun c i => h (.inr (c, i))⟩

private def Conditions (f : Source V m) (x : Bits (Variable V m)) : Prop :=
  (x aVar = 1 ∨ x bVar = 1 ∨ x cVar = 1) ∧
  (x aVar = 0 ∨ x cVar = 0 ∨ x bVar = 1) ∧
  ∀ c : Fin m,
    (x aVar = 0 ∨ x bVar = 0 ∨ x (aux c 0) = 1) ∧
    (x (aux c 0) = 0 ∨ sourceLit f (x ∘ Sum.inl) c 0 ∨ x (aux c 1) = 1) ∧
    (x (aux c 1) = 0 ∨ sourceLit f (x ∘ Sum.inl) c 1 ∨ sourceLit f (x ∘ Sum.inl) c 2)

private theorem original_iff (f : Source V m) (x : Bits (Variable V m)) :
    x ∈ original (literals f) ↔ Conditions f x := by
  change (∀ row, ∃ j, literals f row j x = 1) ↔ _
  simp only [three_slots]
  constructor
  · intro all
    exact ⟨by simpa [literals, clause, three, pos] using all (.inl 0),
      by simpa [literals, clause, three, pos, neg] using all (.inl 1),
      fun c => ⟨by simpa [literals, clause, three, pos, neg] using all (.inr (c, 0)),
        by simpa [literals, clause, three, pos, neg, embedded] using all (.inr (c, 1)),
        by simpa [literals, clause, three, neg, embedded] using all (.inr (c, 2))⟩⟩
  · rintro ⟨monitorClause, link, gates⟩ (row | ⟨c, row⟩)
    · fin_cases row
      · simpa [literals, clause, three, pos] using monitorClause
      · simpa [literals, clause, three, pos, neg] using link
    · fin_cases row
      · simpa [literals, clause, three, pos, neg] using (gates c).1
      · simpa [literals, clause, three, pos, neg, embedded] using (gates c).2.1
      · simpa [literals, clause, three, neg, embedded] using (gates c).2.2

private def assemble (x : Bits V) (abc : Fin 3 → F₂) (tu : Fin m × Fin 2 → F₂) :
    Bits (Variable V m) := Sum.elim x (Sum.elim abc tu)

def Inactive (x : Bits (Variable V m)) : Prop := x aVar = 0 ∨ x bVar = 0

def offModels (f : Source V m) : Set (Bits (Variable V m)) :=
  {x | x ∈ original (literals f) ∧ Inactive x}

private theorem source_satisfiability (f : Source V m) :
    (∃ x : Bits V, ∀ c, ∃ i, sourceLit f x c i) ↔
      ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨decode x, (WideSelectorReduction.source_eval f _).mpr h⟩
  · rintro ⟨x, h⟩
    have decoded : decode (fun v => asBit (x v)) = x := by
      funext v
      cases hv : x v <;> simp [decode, asBit, hv]
    refine ⟨fun v => asBit (x v), ?_⟩
    simpa [sourceLit, decoded] using (WideSelectorReduction.source_eval f _).mp h

private theorem active_projection (f : Source V m) (x : Bits (Variable V m))
    (holds : x ∈ original (literals f)) (a : x aVar = 1) (b : x bVar = 1) :
    ∀ c, ∃ i, sourceLit f (x ∘ Sum.inl) c i := by
  intro c
  have h := (original_iff f x).mp holds
  have t : x (aux c 0) = 1 := by simpa [a, b] using (h.2.2 c).1
  have mid : sourceLit f (x ∘ Sum.inl) c 0 ∨ x (aux c 1) = 1 := by
    simpa [t] using (h.2.2 c).2.1
  rcases mid with l₀ | u
  · exact ⟨0, l₀⟩
  · have last : sourceLit f (x ∘ Sum.inl) c 1 ∨ sourceLit f (x ∘ Sum.inl) c 2 := by
      simpa [u] using (h.2.2 c).2.2
    rcases last with l₁ | l₂
    · exact ⟨1, l₁⟩
    · exact ⟨2, l₂⟩

theorem active_iff (f : Source V m) :
    (∃ x ∈ original (literals f), x aVar = 1 ∧ x bVar = 1) ↔
      ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  classical
  rw [← source_satisfiability]
  constructor
  · rintro ⟨x, holds, a, b⟩
    exact ⟨x ∘ Sum.inl, active_projection f x holds a b⟩
  · rintro ⟨x, holds⟩
    let tu : Fin m × Fin 2 → F₂ := fun pair =>
      if pair.2 = 0 then 1 else if sourceLit f x pair.1 0 then 0 else 1
    let y := assemble x (three 1 1 0) tu
    refine ⟨y, (original_iff f y).mpr ?_, rfl, rfl⟩
    refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), fun c => ⟨Or.inr (Or.inr rfl), ?_, ?_⟩⟩
    · by_cases l₀ : sourceLit f x c 0 <;> simp [y, assemble, tu, l₀]
    · by_cases l₀ : sourceLit f x c 0
      · simp [y, assemble, tu, l₀]
      · have rest : sourceLit f x c 1 ∨ sourceLit f x c 2 := by
          simpa [three_slots, l₀] using holds c
        simpa [y, assemble, tu, l₀] using rest

theorem monitor_isolated_iff (f : Source V m) :
    Isolated (literals f) monitor 0 ↔ ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  constructor
  · intro isolated sat
    obtain ⟨x, hx, a, b⟩ := (active_iff f).mpr sat
    apply isolated x hx 1 (by decide)
    · simpa [literals, monitor, clause, three, pos] using a
    · simpa [literals, monitor, clause, three, pos] using b
  · intro unsat x hx j different a
    have aOne : x aVar = 1 := by simpa [literals, monitor, clause, three, pos] using a
    have notB : x bVar ≠ 1 := fun b => unsat ((active_iff f).mp ⟨x, hx, aOne, b⟩)
    have link := ((original_iff f x).mp hx).2.1
    have cZero : x cVar = 0 := by simpa [aOne, notB] using link
    fin_cases j
    · exact (different rfl).elim
    · simpa [literals, monitor, clause, three, pos] using notB
    · simp [literals, monitor, clause, three, pos, cZero]

theorem monitor_equation_iff (f : Source V m) :
    (∀ p ∈ affineSpan F₂ (lifted (literals f)), p.2 monitor 0 = p.1 aVar) ↔
      ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  have value (x : Bits (Variable V m)) : literals f monitor 0 x = x aVar := by
    rfl
  simpa only [value] using ((equation_iff_isolated (literals f) monitor 0).trans (monitor_isolated_iff f))

private theorem base_models (f : Source V m) (x : Bits V) (abc : Fin 3 → F₂)
    (some : abc 0 = 1 ∨ abc 1 = 1 ∨ abc 2 = 1)
    (link : abc 0 = 0 ∨ abc 2 = 0 ∨ abc 1 = 1)
    (off : abc 0 = 0 ∨ abc 1 = 0) :
    assemble x abc 0 ∈ original (literals f) := by
  apply (original_iff f _).mpr
  exact ⟨some, link, fun _ => ⟨off.imp_right Or.inl, Or.inl rfl, Or.inl rfl⟩⟩

theorem all_monitor_slots_live (f : Source V m) (i : Fin 3) :
    ∃ x ∈ original (literals f), literals f monitor i x = 1 := by
  refine ⟨assemble 0 (Pi.single i 1) 0, base_models f _ _ ?_ ?_ ?_, ?_⟩ <;>
    fin_cases i <;> simp [literals, monitor, clause, three, pos, assemble]

private theorem one_sourceLit (f : Source V m) (c : Fin m) (i : Fin 3) :
    ∃ x, sourceLit f x c i := by
  use fun _ => asBit (f c i).2
  cases sign : (f c i).2 <;> simp [sourceLit, Literal.eval, decode, sign, asBit]

private theorem gate_model (f : Source V m) (x : Bits V) (c : Fin m) (i : Fin 2)
    (lit : sourceLit f x c (if i = 0 then 0 else 1)) :
    assemble x (three 0 0 1) (Pi.single (c, i) 1) ∈ original (literals f) := by
  apply (original_iff f _).mpr
  refine ⟨Or.inr (Or.inr rfl), Or.inl rfl, fun row => ⟨Or.inl rfl, ?_⟩⟩
  by_cases same : row = c
  · subst row
    fin_cases i <;> simp_all [assemble]
  · simp [assemble, same]

private theorem span_top_of_explicit_points [Fintype V] [DecidableEq V]
    (sample : Set (Bits (Variable V m)))
    (base : assemble 0 (three 0 0 1) 0 ∈ sample)
    (eachInput : ∀ v : V, assemble (Pi.single v 1) (three 0 0 1) 0 ∈ sample)
    (eachMonitor : ∀ i : Fin 3, assemble 0 (Pi.single i 1) 0 ∈ sample)
    (monitorPair : assemble 0 (three 0 1 1) 0 ∈ sample)
    (eachGate : ∀ c i, ∃ x, assemble x (three 0 0 1) 0 ∈ sample ∧
      assemble x (three 0 0 1) (Pi.single (c, i) 1) ∈ sample) :
    affineSpan F₂ sample = ⊤ := by
  let hull := affineSpan F₂ sample
  let pB : Bits (Variable V m) := assemble 0 (three 0 1 0) 0
  let pC : Bits (Variable V m) := assemble 0 (three 0 0 1) 0
  let pBC : Bits (Variable V m) := assemble 0 (three 0 1 1) 0
  have hB : pB ∈ hull := by
    apply subset_affineSpan
    have equal : (Pi.single (1 : Fin 3) 1 : Fin 3 → F₂) = three 0 1 0 := by
      funext i
      fin_cases i <;> decide
    simpa [pB, equal] using eachMonitor 1
  have hBC : pBC ∈ hull := subset_affineSpan _ _ monitorPair
  have hC : pC ∈ hull := subset_affineSpan _ _ base
  have hZero : (0 : Bits (Variable V m)) ∈ hull := by
    have derived := hull.smul_vsub_vadd_mem 1 hC hBC hB
    change (1 : F₂) • (pC - pBC) + pB ∈ hull at derived
    rw [one_smul] at derived
    have cancels : pC - pBC + pB = 0 := by
      have two : (1 : F₂) + 1 = 0 := by decide
      funext v
      rcases v with v | (i | a)
      · simp [pC, pBC, pB, assemble]
      · fin_cases i <;> simp [pC, pBC, pB, assemble, three, two]
      · simp [pC, pBC, pB, assemble]
    rwa [cancels] at derived
  have twice : affineSpan F₂ (hull : Set (Bits (Variable V m))) = ⊤ := by
    apply ImplicationAffineHull.span_top_of_toggles _ ⟨0, hZero⟩
    intro v
    rcases v with v | (i | ⟨c, i⟩)
    · refine ⟨pC, hC, assemble (Pi.single v 1) (three 0 0 1) 0,
        subset_affineSpan _ _ (eachInput v), ?_⟩
      funext w
      rcases w with w | (j | q) <;> simp [pC, assemble, Pi.single_apply]
    · refine ⟨0, hZero, assemble 0 (Pi.single i 1) 0, subset_affineSpan _ _ (eachMonitor i), ?_⟩
      rw [sub_zero]
      funext w
      rcases w with w | (j | q) <;> simp [assemble, Pi.single_apply]
    · obtain ⟨x, lower, upper⟩ := eachGate c i
      refine ⟨assemble x (three 0 0 1) 0, subset_affineSpan _ _ lower,
        assemble x (three 0 0 1) (Pi.single (c, i) 1), subset_affineSpan _ _ upper, ?_⟩
      funext w
      rcases w with w | (j | q) <;> simp [assemble, Pi.single_apply]
  rwa [AffineSubspace.affineSpan_coe] at twice

private theorem baseline (f : Source V m) (x : Bits V) :
    assemble x (three 0 0 1) 0 ∈ offModels f :=
  ⟨base_models f _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩

theorem original_hull_top [Fintype V] [DecidableEq V] (f : Source V m) :
    affineSpan F₂ (original (literals f)) = ⊤ := by
  apply span_top_of_explicit_points _ (baseline f 0).1 (fun v => (baseline f (Pi.single v 1)).1)
  · intro i
    apply base_models
    all_goals fin_cases i <;> simp
  · exact base_models f _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl)
  · intro c i
    obtain ⟨x, lit⟩ := one_sourceLit f c (if i = 0 then 0 else 1)
    exact ⟨x, (baseline f x).1, gate_model f x c i lit⟩

private def bits : List F₂ := [0, 1]

private theorem mem_bits (b : F₂) : b ∈ bits := by
  rcases AffinePivotDefect.bit_cases b with h | h <;> simp [bits, h]

private def tripleBits : List (Fin 3 → F₂) :=
  bits.flatMap fun a => bits.flatMap fun b => bits.map (three a b)

private def two (a b : F₂) (i : Fin 2) : F₂ := if i = 0 then a else b

private def pairBits : List (Fin 2 → F₂) :=
  bits.flatMap fun a => bits.map (two a)

private theorem mem_tripleBits (x : Fin 3 → F₂) : x ∈ tripleBits := by
  refine List.mem_flatMap.mpr ⟨x 0, mem_bits _, List.mem_flatMap.mpr
    ⟨x 1, mem_bits _, List.mem_map.mpr ⟨x 2, mem_bits _, ?_⟩⟩⟩
  funext i
  fin_cases i <;> rfl

private theorem mem_pairBits (x : Fin 2 → F₂) : x ∈ pairBits := by
  refine List.mem_flatMap.mpr ⟨x 0, mem_bits _, List.mem_map.mpr ⟨x 1, mem_bits _, ?_⟩⟩
  funext i
  fin_cases i <;> rfl

variable [DecidableEq V]

private def localInput (f : Source V m) (c : Fin m) (bits : Fin 3 → F₂) (v : V) : F₂ :=
  if v = (f c 0).1 then bits 0 else if v = (f c 1).1 then bits 1
  else if v = (f c 2).1 then bits 2 else 0

private theorem localInput_agrees (f : Source V m) (c : Fin m) (x : Bits V) (i : Fin 3) :
    localInput f c (fun j => x (f c j).1) (f c i).1 = x (f c i).1 := by
  unfold localInput
  split_ifs with zero one last
  · rw [zero]
  · rw [one]
  · rw [last]
  · fin_cases i <;> contradiction

private def localPoint (f : Source V m) (c : Fin m) (abc x : Fin 3 → F₂)
    (tu : Fin 2 → F₂) : Bits (Variable V m) :=
  assemble (localInput f c x) abc (fun p => if p.1 = c then tu p.2 else 0)

private def monitorOf (x : Bits (Variable V m)) (i : Fin 3) : F₂ := x (.inr (.inl i))

private def projectMonitor (x : Bits (Variable V m)) : Bits (Variable V m) :=
  assemble 0 (monitorOf x) 0

private def projectClause (f : Source V m) (c : Fin m) (x : Bits (Variable V m)) :
    Bits (Variable V m) :=
  localPoint f c (monitorOf x) (fun i => x (.inl (f c i).1)) (fun i => x (aux c i))

private theorem local_literal (f : Source V m) (c : Fin m) (x : Bits (Variable V m))
    (i : Fin 3) :
    sourceLit f (projectClause f c x ∘ Sum.inl) c i ↔ sourceLit f (x ∘ Sum.inl) c i := by
  have agrees : (projectClause f c x) (.inl (f c i).1) = x (.inl (f c i).1) :=
    localInput_agrees f c (x ∘ Sum.inl) i
  simp [sourceLit, Literal.eval, decode, agrees]

omit [DecidableEq V] in
private theorem monitor_off (f : Source V m) {x : Bits (Variable V m)} (hx : x ∈ offModels f) :
    projectMonitor x ∈ offModels f := by
  have config := (original_iff f x).mp hx.1
  exact ⟨base_models f 0 (monitorOf x) config.1 config.2.1 hx.2, hx.2⟩

private theorem clause_off (f : Source V m) (c : Fin m) {x : Bits (Variable V m)}
    (hx : x ∈ offModels f) : projectClause f c x ∈ offModels f := by
  have config := (original_iff f x).mp hx.1
  refine ⟨(original_iff f _).mpr ⟨config.1, config.2.1, ?_⟩, hx.2⟩
  intro k
  refine ⟨hx.2.imp_right Or.inl, ?_⟩
  by_cases same : k = c
  · subst k
    have auxEq (i : Fin 2) : projectClause f c x (aux c i) = x (aux c i) := by
      simp [projectClause, localPoint, assemble]
    simpa only [auxEq, local_literal] using (config.2.2 c).2
  · simp [projectClause, localPoint, assemble, same]

private theorem literalMap_agrees {X : Type} (lit : Literal X) {x y : Bits X}
    (same : x lit.1 = y lit.1) : literalMap lit x = literalMap lit y := by
  rcases lit with ⟨v, b⟩
  cases b <;> simp [literalMap, same]

omit [DecidableEq V] in
private theorem monitor_slot (f : Source V m) (x : Bits (Variable V m))
    (c : Fin 2) (i : Fin 3) :
    literals f (.inl c) i (projectMonitor x) = literals f (.inl c) i x := by
  apply literalMap_agrees
  fin_cases c <;> fin_cases i <;> rfl

private theorem clause_slot (f : Source V m) (x : Bits (Variable V m))
    (c : Fin m) (row i : Fin 3) :
    literals f (.inr (c, row)) i (projectClause f c x) = literals f (.inr (c, row)) i x := by
  apply literalMap_agrees
  have agree (j : Fin 3) : localInput f c (fun k => x (.inl (f c k).1)) (f c j).1 =
      x (.inl (f c j).1) :=
    localInput_agrees f c (x ∘ Sum.inl) j
  fin_cases row <;> fin_cases i <;>
    simp [clause, three, inputAtom, agree, projectClause, localPoint, assemble, monitorOf]

private def localCandidates (f : Source V m) (c : Fin m) : List (Bits (Variable V m)) :=
  tripleBits.flatMap fun abc => tripleBits.flatMap fun x => pairBits.map (localPoint f c abc x)

private def monitorCandidates : List (Bits (Variable V m)) :=
  tripleBits.map fun abc => assemble 0 abc 0

private def gateInput (f : Source V m) (c : Fin m) (i : Fin 2) : Bits V :=
  fun _ => asBit (f c (if i = 0 then 0 else 1)).2

omit [DecidableEq V] in
private theorem gateInput_lit (f : Source V m) (c : Fin m) (i : Fin 2) :
    sourceLit f (gateInput f c i) c (if i = 0 then 0 else 1) := by
  unfold gateInput
  let k : Fin 3 := if i = 0 then 0 else 1
  change sourceLit f (fun _ => asBit (f c k).2) c k
  cases sign : (f c k).2 <;> simp [sourceLit, Literal.eval, decode, sign, asBit]

private def gateCandidates (f : Source V m) (c : Fin m) : List (Bits (Variable V m)) :=
  (List.finRange 2).flatMap fun i =>
    [assemble (gateInput f c i) (three 0 0 1) 0,
      assemble (gateInput f c i) (three 0 0 1) (Pi.single (c, i) 1)]

def seedCandidates (f : Source V m) (labels : List V) : List (Bits (Variable V m)) :=
  monitorCandidates ++
    (labels.map fun v => assemble (Pi.single v 1) (three 0 0 1) 0) ++
    (List.finRange m).flatMap fun c => localCandidates f c ++ gateCandidates f c

def seed (f : Source V m) (labels : List V) : List (Bits (Variable V m)) :=
  (seedCandidates f labels).filter fun x =>
    decide (x aVar = 0 ∨ x bVar = 0) && (encodedCNF f).eval (decode x)

private theorem mem_seed (f : Source V m) (labels : List V) (x : Bits (Variable V m)) :
    x ∈ seed f labels ↔ x ∈ seedCandidates f labels ∧ x ∈ offModels f := by
  simp only [seed, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, encoded_eval,
    offModels, Set.mem_ofPred_eq, Inactive]
  exact ⟨fun ⟨listed, off, model⟩ => ⟨listed, model, off⟩,
    fun ⟨listed, model, off⟩ => ⟨listed, off, model⟩⟩

theorem seed_off (f : Source V m) (labels : List V) {x : Bits (Variable V m)}
    (inSeed : x ∈ seed f labels) : x ∈ offModels f :=
  ((mem_seed f labels x).mp inSeed).2

theorem candidate_count (f : Source V m) (labels : List V) :
    (seedCandidates f labels).length = labels.length + 260 * m + 8 := by
  have t : tripleBits.length = 8 := by decide
  have p : pairBits.length = 4 := by decide
  simp [seedCandidates, localCandidates, gateCandidates, monitorCandidates, List.length_flatMap,
    t, p, Nat.mul_comm]
  omega

theorem seed_count (f : Source V m) (labels : List V) :
    (seed f labels).length ≤ labels.length + 260 * m + 8 := by
  rw [← candidate_count f labels]
  exact List.length_filter_le ..

private theorem monCandidate (f : Source V m) (labels : List V) (abc : Fin 3 → F₂) :
    assemble 0 abc 0 ∈ seedCandidates f labels := by
  have listed : (assemble (0 : Bits V) abc 0 : Bits (Variable V m)) ∈ monitorCandidates :=
    List.mem_map.mpr ⟨abc, mem_tripleBits abc, rfl⟩
  simp [seedCandidates, listed]

private theorem blockCandidate (f : Source V m) (labels : List V) (c : Fin m)
    {x : Bits (Variable V m)} (hx : x ∈ localCandidates f c ++ gateCandidates f c) :
    x ∈ seedCandidates f labels := by
  have block : x ∈ (List.finRange m).flatMap (fun k => localCandidates f k ++ gateCandidates f k) :=
    List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hx⟩
  simp [seedCandidates, block]

theorem seed_matches_row (f : Source V m) (labels : List V) (row : Row m)
    {x : Bits (Variable V m)} (hx : x ∈ offModels f) :
    ∃ y ∈ seed f labels, ∀ i, literals f row i y = literals f row i x := by
  rcases row with i | ⟨c, i⟩
  · refine ⟨projectMonitor x, (mem_seed f labels _).mpr ⟨monCandidate f labels _, monitor_off f hx⟩, ?_⟩
    exact monitor_slot f x i
  · refine ⟨projectClause f c x, (mem_seed f labels _).mpr ⟨?_, clause_off f c hx⟩, clause_slot f x c i⟩
    apply blockCandidate f labels c
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨monitorOf x, mem_tripleBits _, List.mem_flatMap.mpr
      ⟨_, mem_tripleBits _, List.mem_map.mpr ⟨_, mem_pairBits _, rfl⟩⟩⟩

theorem seed_original_hull [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) :
    affineSpan F₂ (TernarySelectorWitnesses.sampleSet (seed f labels)) = ⊤ := by
  apply span_top_of_explicit_points
  · exact (mem_seed f labels _).mpr ⟨monCandidate f labels _, baseline f 0⟩
  · intro v
    apply (mem_seed f labels _).mpr
    refine ⟨?_, baseline f (Pi.single v 1)⟩
    have listed : assemble (Pi.single v 1) (three 0 0 1) (0 : Fin m × Fin 2 → F₂) ∈
        labels.map (fun w => assemble (Pi.single w 1) (three 0 0 1) 0) :=
      List.mem_map.mpr ⟨v, complete v, rfl⟩
    simp [seedCandidates, listed]
  · intro i
    apply (mem_seed f labels _).mpr
    refine ⟨monCandidate f labels _, ⟨?_, ?_⟩⟩
    · apply base_models
      all_goals fin_cases i <;> simp
    · fin_cases i <;> simp [Inactive, assemble]
  · exact (mem_seed f labels _).mpr
      ⟨monCandidate f labels _,
        ⟨base_models f _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩⟩
  · intro c i
    have listed (x : Bits (Variable V m))
        (h : x = assemble (gateInput f c i) (three 0 0 1) 0 ∨
          x = assemble (gateInput f c i) (three 0 0 1) (Pi.single (c, i) 1)) :
        x ∈ seedCandidates f labels := by
      apply blockCandidate f labels c
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simpa using h⟩
    refine ⟨gateInput f c i, ?_, ?_⟩
    · exact (mem_seed f labels _).mpr ⟨listed _ (Or.inl rfl), baseline f _⟩
    · exact (mem_seed f labels _).mpr
        ⟨listed _ (Or.inr rfl), gate_model f _ c i (gateInput_lit f c i), Or.inl rfl⟩

abbrev SeedSet (f : Source V m) (labels : List V) :=
  TernarySelectorWitnesses.sampleSet (seed f labels)

theorem seed_sound (f : Source V m) (labels : List V) : SeedSet f labels ⊆ original (literals f) :=
  fun _ hx => (seed_off f labels hx).1

omit [DecidableEq V] in
private theorem both_on (x : Bits (Variable V m)) :
    ¬ Inactive x ↔ x aVar = 1 ∧ x bVar = 1 := by
  unfold Inactive
  rcases AffinePivotDefect.bit_cases (x aVar) with a | a <;>
    rcases AffinePivotDefect.bit_cases (x bVar) with b | b <;> simp [a, b]

theorem seed_monitor_isolated (f : Source V m) (labels : List V) :
    IsolatedOn (literals f) (SeedSet f labels) monitor 0 := by
  intro x taken i different yesA
  have holds := seed_off f labels taken
  have aOne : x aVar = 1 := by simpa [literals, monitor, clause, three, pos] using yesA
  have bZero : x bVar = 0 := holds.2.resolve_left (by simp [aOne])
  have link := ((original_iff f x).mp holds.1).2.1
  have cZero : x cVar = 0 := by simpa [aOne, bZero] using link
  fin_cases i
  · exact (different rfl).elim
  · simp [literals, monitor, clause, three, pos, bZero]
  · simp [literals, monitor, clause, three, pos, cZero]

theorem warm_query_iff [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) (x : Bits (Variable V m)) :
    TernarySelectorWitnesses.Query (literals f) (SeedSet f labels) x ↔
      x ∈ original (literals f) ∧ x aVar = 1 ∧ x bVar = 1 := by
  constructor
  · rintro ⟨model, outside | ⟨row, i, j, alone, different, yesI, yesJ⟩⟩
    · rw [seed_original_hull f labels complete] at outside
      exact (outside (by simp)).elim
    · refine ⟨model, (both_on x).mp ?_⟩
      intro off
      obtain ⟨y, hy, agrees⟩ := seed_matches_row f labels row ⟨model, off⟩
      exact alone y hy j different ((agrees i).trans yesI) ((agrees j).trans yesJ)
  · rintro ⟨model, a, b⟩
    refine ⟨model, Or.inr ⟨monitor, 0, 1, seed_monitor_isolated f labels, by decide, ?_, ?_⟩⟩
    · simpa [literals, monitor, clause, three, pos] using a
    · simpa [literals, monitor, clause, three, pos] using b

theorem warm_search_iff [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) :
    (∃ x, TernarySelectorWitnesses.Query (literals f) (SeedSet f labels) x) ↔
      ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  simp_rw [warm_query_iff f labels complete]
  exact active_iff f

theorem warm_stop_iff [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) :
    TernarySelectorWitnesses.hull (literals f) (SeedSet f labels) = affineSpan F₂ (lifted (literals f)) ↔
      ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  rw [← TernarySelectorWitnesses.hull_original,
    TernarySelectorWitnesses.complete_iff (literals f) (seed_sound f labels)]
  simpa only [not_exists] using not_congr (warm_search_iff f labels complete)

private def OffPair (f : Source V m) (row : Row m) (i j : Fin 3) : Prop :=
  ∃ x ∈ offModels f, literals f row i x = 1 ∧ literals f row j x = 1

private theorem seen_pair (f : Source V m) (labels : List V) {row : Row m} {i j : Fin 3}
    (different : j ≠ i) (pair : OffPair f row i j) :
    ¬ IsolatedOn (literals f) (SeedSet f labels) row i := by
  rintro alone
  obtain ⟨x, hx, yesI, yesJ⟩ := pair
  obtain ⟨y, hy, agreement⟩ := seed_matches_row f labels row hx
  exact alone y hy j different ((agreement i).trans yesI) ((agreement j).trans yesJ)

omit [DecidableEq V] in
private theorem swap_pair (f : Source V m) {row : Row m} {i j : Fin 3} :
    OffPair f row i j → OffPair f row j i := by
  rintro ⟨x, hx, yesI, yesJ⟩
  exact ⟨x, hx, yesJ, yesI⟩

omit [DecidableEq V] in
private theorem pairs_away_from_monitor (f : Source V m) (row : Row m)
    (other : row ≠ monitor) :
    OffPair f row 0 1 ∧ OffPair f row 0 2 := by
  rcases row with r | ⟨c, r⟩
  · fin_cases r
    · exact (other rfl).elim
    · let x : Bits (Variable V m) := assemble 0 (three 0 1 0) 0
      have hx : x ∈ offModels f :=
        ⟨base_models f _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩
      refine ⟨⟨x, hx, ?_, ?_⟩, ⟨x, hx, ?_, ?_⟩⟩ <;>
        simp [literals, clause, three, pos, neg, x, assemble]
  · fin_cases r
    · let x := assemble (gateInput f c 0) (three 0 0 1) (Pi.single (c, 0) 1)
      have hx : x ∈ offModels f := ⟨gate_model f _ c 0 (gateInput_lit f c 0), Or.inl rfl⟩
      refine ⟨⟨x, hx, ?_, ?_⟩, ⟨x, hx, ?_, ?_⟩⟩ <;>
        simp [literals, clause, three, pos, neg, x, assemble]
    · let lower : Bits (Variable V m) := assemble (gateInput f c 0) (three 0 0 1) 0
      let upper := assemble (gateInput f c 1) (three 0 0 1) (Pi.single (c, 1) 1)
      have midLit : sourceLit f (lower ∘ Sum.inl) c 0 := gateInput_lit f c 0
      have hu : upper ∈ offModels f := ⟨gate_model f _ c 1 (gateInput_lit f c 1), Or.inl rfl⟩
      refine ⟨⟨lower, baseline f _, ?_, ?_⟩, ⟨upper, hu, ?_, ?_⟩⟩
      · simp [literals, clause, three, neg, lower, assemble]
      · simpa [literals, clause, three, embedded] using midLit
      · simp [literals, clause, three, neg, upper, assemble]
      · simp [literals, clause, three, pos, upper, assemble]
    · let x : Bits (Variable V m) := assemble (gateInput f c 1) (three 0 0 1) 0
      obtain ⟨input, lit₂⟩ := one_sourceLit f c 2
      let y := assemble input (three 0 0 1) (0 : Fin m × Fin 2 → F₂)
      have first : sourceLit f (x ∘ Sum.inl) c 1 := gateInput_lit f c 1
      have second : sourceLit f (y ∘ Sum.inl) c 2 := lit₂
      refine ⟨⟨x, baseline f _, ?_, ?_⟩, ⟨y, baseline f _, ?_, ?_⟩⟩
      · simp [literals, clause, three, neg, x, assemble]
      · simpa [literals, clause, three, embedded] using first
      · simp [literals, clause, three, neg, y, assemble]
      · simpa [literals, clause, three, embedded] using second

theorem only_seed_isolated (f : Source V m) (labels : List V) (row : Row m) (i : Fin 3) :
    IsolatedOn (literals f) (SeedSet f labels) row i ↔ row = monitor ∧ i = 0 := by
  constructor
  · intro alone
    have same : row = monitor := by
      by_contra different
      obtain ⟨first, second⟩ := pairs_away_from_monitor f row different
      fin_cases i
      · exact seen_pair f labels (by decide) first alone
      · exact seen_pair f labels (by decide) (swap_pair f first) alone
      · exact seen_pair f labels (by decide) (swap_pair f second) alone
    subst row
    refine ⟨rfl, ?_⟩
    let x : Bits (Variable V m) := assemble 0 (three 0 1 1) 0
    have hx : x ∈ offModels f :=
      ⟨base_models f _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩
    have pair : OffPair f monitor 1 2 := ⟨x, hx, rfl, rfl⟩
    fin_cases i
    · rfl
    · exact (seen_pair f labels (by decide) pair alone).elim
    · exact (seen_pair f labels (by decide) (swap_pair f pair) alone).elim
  · rintro ⟨rfl, rfl⟩
    exact seed_monitor_isolated f labels

open TernarySelectorWitnesses (hull Query)
open GuardedParityHull (parityContext)

theorem seed_hull_description [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) (p : Point (Variable V m) (Row m)) :
    p ∈ hull (literals f) (SeedSet f labels) ↔
      p ∈ parityContext (Variable V m) (Row m) (Fin 3) ∧ p.2 monitor 0 = p.1 aVar := by
  rw [hull, mem_sample_hull_iff (literals f) (seed_sound f labels),
    seed_original_hull f labels complete]
  constructor
  · rintro ⟨_, parity, eqs⟩
    exact ⟨parity, eqs monitor 0 (seed_monitor_isolated f labels)⟩
  · rintro ⟨parity, equation⟩
    refine ⟨by simp, parity, ?_⟩
    intro row i isolated
    obtain ⟨rfl, rfl⟩ := (only_seed_isolated f labels row i).mp isolated
    exact equation

theorem after_warm_witness_is_parity [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) {x : Bits (Variable V m)}
    (useful : Query (literals f) (SeedSet f labels) x) :
    hull (literals f) (insert x (SeedSet f labels)) =
      parityContext (Variable V m) (Row m) (Fin 3) := by
  have valid : insert x (SeedSet f labels) ⊆ original (literals f) :=
    Set.insert_subset_iff.mpr ⟨useful.1, seed_sound f labels⟩
  have top : affineSpan F₂ (insert x (SeedSet f labels)) = ⊤ := by
    rw [← top_le_iff, ← seed_original_hull f labels complete]
    exact affineSpan_mono F₂ (Set.subset_insert x _)
  have nonisolated (row : Row m) (i : Fin 3) : ¬ IsolatedOn (literals f) (insert x (SeedSet f labels)) row i := by
    intro alone
    have old : IsolatedOn (literals f) (SeedSet f labels) row i :=
      fun p hp => alone p (Set.mem_insert_of_mem x hp)
    obtain ⟨rfl, rfl⟩ := (only_seed_isolated f labels row i).mp old
    have active := (warm_query_iff f labels complete x).mp useful
    exact alone x (Set.mem_insert x _) 1 (by decide) active.2.1 active.2.2
  apply le_antisymm
  · exact affineSpan_le.mpr fun _ h => h.1.1
  · intro p parity
    apply (mem_sample_hull_iff (literals f) valid p).mpr
    exact ⟨by simp [top], parity, fun row i alone => (nonisolated row i alone).elim⟩

theorem one_warm_witness_completes [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) {x : Bits (Variable V m)}
    (useful : Query (literals f) (SeedSet f labels) x) :
    hull (literals f) (insert x (SeedSet f labels)) = affineSpan F₂ (lifted (literals f)) := by
  apply le_antisymm
  · exact affineSpan_mono F₂ fun _ h => h.1
  · rw [after_warm_witness_is_parity f labels complete useful]
    exact affineSpan_le.mpr fun _ h => h.1

theorem native_warm_search_iff {n : Nat} (f : Source (Fin n) m) :
    (∃ x, Query (literals f) (SeedSet f (List.finRange n)) x) ↔
      ∃ x : Fin n → Bool, (sourceCNF f).eval x = true :=
  warm_search_iff f _ List.mem_finRange

theorem recover_source_model [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) {x : Bits (Variable V m)}
    (useful : Query (literals f) (SeedSet f labels) x) :
    (sourceCNF f).eval (decode (x ∘ Sum.inl)) = true := by
  obtain ⟨holds, a, b⟩ := (warm_query_iff f labels complete x).mp useful
  exact (WideSelectorReduction.source_eval f _).mpr (active_projection f x holds a b)

open AffineSubspace Module

private theorem rank_drop_one {E : Type} [AddCommGroup E] [Module F₂ E] [FiniteDimensional F₂ E]
    (small large : AffineSubspace F₂ E) (check : E →ₗ[F₂] F₂)
    (cut : ∀ x, x ∈ small ↔ x ∈ large ∧ check x = 0) {base outside : E}
    (inSmall : base ∈ small) (inLarge : outside ∈ large) (checkOne : check outside = 1) :
    finrank F₂ large.direction = finrank F₂ small.direction + 1 := by
  let read : large.direction →ₗ[F₂] F₂ := check.comp large.direction.subtype
  have baseGood := (cut base).mp inSmall
  have centered (d : E) : d ∈ small.direction ↔ d ∈ large.direction ∧ check d = 0 := by
    constructor
    · intro mem
      obtain ⟨x, hx, difference⟩ := (mem_direction_iff_eq_vsub_right inSmall d).mp mem
      change d = x - base at difference
      have xGood := (cut x).mp hx
      rw [difference]
      exact ⟨vsub_mem_direction xGood.1 baseGood.1, by rw [map_sub, xGood.2, baseGood.2, sub_self]⟩
    · rintro ⟨direction, zero⟩
      apply (mem_direction_iff_eq_vsub_right inSmall d).mpr
      refine ⟨d + base, (cut _).mpr ⟨vadd_mem_of_mem_direction direction baseGood.1,
        by rw [map_add, zero, baseGood.2, zero_add]⟩, ?_⟩
      change d = (d + base) - base
      simp
  have kerMap : read.ker.map large.direction.subtype = small.direction := by
    ext d
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (centered u).mpr ⟨u.property, LinearMap.mem_ker.mp hu⟩
    · intro inside
      obtain ⟨hd, zero⟩ := (centered d).mp inside
      exact ⟨⟨d, hd⟩, LinearMap.mem_ker.mpr zero, rfl⟩
  have dimKer : finrank F₂ read.ker = finrank F₂ small.direction := by
    have equiv := Submodule.equivMapOfInjective large.direction.subtype Subtype.val_injective read.ker
    exact equiv.finrank_eq.trans (congrArg (fun s : Submodule F₂ E => finrank F₂ s) kerMap)
  have surj : Function.Surjective read := by
    intro bit
    rcases AffinePivotDefect.bit_cases bit with h | h
    · exact ⟨0, by simp [h]⟩
    · refine ⟨⟨outside - base, vsub_mem_direction inLarge baseGood.1⟩, ?_⟩
      change check (outside - base) = bit
      rw [map_sub, checkOne, baseGood.2, sub_zero, h]
  have dimRange : finrank F₂ read.range = 1 := by
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_self]
  calc
    finrank F₂ large.direction = finrank F₂ read.range + finrank F₂ read.ker :=
      read.finrank_range_add_finrank_ker.symm
    _ = finrank F₂ small.direction + 1 := by rw [dimRange, dimKer, Nat.add_comm]

theorem seed_codimension_one [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) :
    finrank F₂ (parityContext (Variable V m) (Row m) (Fin 3)).direction =
      finrank F₂ (hull (literals f) (SeedSet f labels)).direction + 1 := by
  let check : Point (Variable V m) (Row m) →ₗ[F₂] F₂ :=
    { toFun := fun p => p.2 monitor 0 - p.1 aVar
      map_add' := by
        intro x y
        change (x.2 monitor 0 + y.2 monitor 0) - (x.1 aVar + y.1 aVar) =
          (x.2 monitor 0 - x.1 aVar) + (y.2 monitor 0 - y.1 aVar)
        abel
      map_smul' := by
        intro k p
        change k * p.2 monitor 0 - k * p.1 aVar = k * (p.2 monitor 0 - p.1 aVar)
        rw [mul_sub] }
  let q : Selectors (Row m) := GuardedParityHull.oneHot (fun _ => 1)
  have baseParity : ((0 : Bits (Variable V m)), q) ∈ parityContext (Variable V m) (Row m) (Fin 3) :=
    GuardedParityHull.oneHot_in_context _ _
  have highParity : ((fun _ : Variable V m => 1), q) ∈ parityContext (Variable V m) (Row m) (Fin 3) :=
    GuardedParityHull.oneHot_in_context _ _
  have zero : q monitor 0 = 0 := by simp [q, GuardedParityHull.oneHot]
  have baseSmall : ((0 : Bits (Variable V m)), q) ∈ hull (literals f) (SeedSet f labels) :=
    (seed_hull_description f labels complete _).mpr ⟨baseParity, zero⟩
  refine rank_drop_one _ _ check ?_ baseSmall highParity ?_
  · intro p
    have equation : check p = 0 ↔ p.2 monitor 0 = p.1 aVar := sub_eq_zero
    rw [equation]
    exact seed_hull_description f labels complete p
  · change q monitor 0 - 1 = 1
    rw [zero]
    decide

theorem exact_warm_rank_gap [Fintype V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) (sat : ∃ x : V → Bool, (sourceCNF f).eval x = true) :
    finrank F₂ (affineSpan F₂ (lifted (literals f))).direction =
      finrank F₂ (hull (literals f) (SeedSet f labels)).direction + 1 := by
  obtain ⟨x, useful⟩ := (warm_search_iff f labels complete).mpr sat
  rw [← one_warm_witness_completes f labels complete useful, after_warm_witness_is_parity f labels complete useful]
  exact seed_codimension_one f labels complete

end TernarySelectorProbeHardness

#print axioms TernarySelectorProbeHardness.encoded_eval
#print axioms TernarySelectorProbeHardness.encoded_count
#print axioms TernarySelectorProbeHardness.variable_count
#print axioms TernarySelectorProbeHardness.monitor_equation_iff
#print axioms TernarySelectorProbeHardness.all_monitor_slots_live
#print axioms TernarySelectorProbeHardness.original_hull_top
#print axioms TernarySelectorProbeHardness.seed_count
#print axioms TernarySelectorProbeHardness.seed_matches_row
#print axioms TernarySelectorProbeHardness.seed_original_hull
#print axioms TernarySelectorProbeHardness.warm_search_iff
#print axioms TernarySelectorProbeHardness.warm_stop_iff
#print axioms TernarySelectorProbeHardness.seed_hull_description
#print axioms TernarySelectorProbeHardness.native_warm_search_iff
#print axioms TernarySelectorProbeHardness.recover_source_model
#print axioms TernarySelectorProbeHardness.one_warm_witness_completes
#print axioms TernarySelectorProbeHardness.exact_warm_rank_gap
