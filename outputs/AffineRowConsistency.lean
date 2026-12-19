import AffinePivotDefect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The exact consistency constraints after assigning distinct row forms
    independent Boolean variables. Each nonbasis row contributes one XOR
    equation, and there are exactly defect(S) of them. -/

namespace AffinePivotDefect

open Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V] [DecidableEq V]

omit [DecidableEq V] in
private theorem extendsIndependent (b : Finset V) (independent : LinearIndepOn F₂ id (b : Set V))
    (values : V → F₂) :
    ∃ x : V →ₗ[F₂] F₂, ∀ r ∈ b, x r = values r := by
  let basis := Basis.extend independent
  let x := basis.constr F₂ (fun i => values i.val)
  refine ⟨x, fun r hr => ?_⟩
  let i : independent.extend (Set.subset_univ (b : Set V)) :=
    ⟨r, Basis.subset_extend independent hr⟩
  have eq : basis i = r := Basis.extend_apply_self independent i
  calc
    x r = x (basis i) := congrArg x eq.symm
    _ = values i.val := by exact Basis.constr_basis basis F₂ (fun i => values i.val) i
    _ = values r := rfl

def HoldsBits (f : ClauseSet V) (values : V → F₂) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, values l.1 = l.2

def Consistent (s b : Finset V) (coeff : V → b → F₂) (values : V → F₂) : Prop :=
  ∀ r ∈ s \ b, values r = ∑ k : b, coeff r k * values k.val

theorem relation_count (s b : Finset V) (included : b ⊆ s)
    (independent : LinearIndepOn F₂ id (b : Set V))
    (sameSpan : Submodule.span F₂ (b : Set V) = Submodule.span F₂ (s : Set V)) :
    (s \ b).card = defect s := by
  rw [Finset.card_sdiff_of_subset included, defect, ← sameSpan, finrank_span_finset_eq_card independent]

theorem consistency_iff_extends (s b : Finset V) (coeff : V → b → F₂)
    (included : b ⊆ s)
    (independent : LinearIndepOn F₂ id (b : Set V))
    (reconstruct : ∀ r ∈ s \ b, (∑ k : b, coeff r k • k.val) = r) (values : V → F₂) :
    Consistent s b coeff values ↔ ∃ x : V →ₗ[F₂] F₂, ∀ r ∈ s, x r = values r := by
  classical
  constructor
  · intro holds
    obtain ⟨x, onBasis⟩ := extendsIndependent b independent values
    refine ⟨x, fun r hr => ?_⟩
    by_cases basic : r ∈ b
    · exact onBasis r basic
    · have extra : r ∈ s \ b := Finset.mem_sdiff.mpr ⟨hr, basic⟩
      calc
        x r = x (∑ k : b, coeff r k • k.val) := congrArg x (reconstruct r extra).symm
        _ = ∑ k : b, coeff r k * values k.val := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_smul, onBasis k.val k.property]
          rfl
        _ = values r := (holds r extra).symm
  · rintro ⟨x, agrees⟩ r hr
    have rIn := (Finset.mem_sdiff.mp hr).1
    calc
      values r = x r := (agrees r rIn).symm
      _ = x (∑ k : b, coeff r k • k.val) := congrArg x (reconstruct r hr).symm
      _ = ∑ k : b, coeff r k * x k.val := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul]
        rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [agrees k.val (included k.property)]

theorem affineCNF_iff_bits_and_relations (f : ClauseSet V) (s b : Finset V) (coeff : V → b → F₂)
    (included : b ⊆ s)
    (used : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ s)
    (independent : LinearIndepOn F₂ id (b : Set V))
    (reconstruct : ∀ r ∈ s \ b, (∑ k : b, coeff r k • k.val) = r) :
    (∃ x : V →ₗ[F₂] F₂, Satisfied f x) ↔ ∃ values, HoldsBits f values ∧ Consistent s b coeff values := by
  constructor
  · rintro ⟨x, witness⟩
    refine ⟨x, witness, ?_⟩
    intro r hr
    have h := congrArg x (reconstruct r hr).symm
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  · rintro ⟨values, w, holds⟩
    obtain ⟨x, agrees⟩ :=
      (consistency_iff_extends s b coeff included independent reconstruct values).mp holds
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨l, hl, bit⟩ := w c hc
    exact ⟨l, hl, (agrees l.1 (used c hc l hl)).trans bit⟩

theorem defect_union_le_of_span (s t : Finset V) (independent : LinearIndepOn F₂ id (s : Set V))
    (inSpan : (t : Set V) ⊆ Submodule.span F₂ (s : Set V)) : defect (s ∪ t) ≤ t.card := by
  have spans : Submodule.span F₂ ((s ∪ t : Finset V) : Set V) = Submodule.span F₂ (s : Set V) := by
    rw [Finset.coe_union, Submodule.span_union]
    exact sup_eq_left.mpr (Submodule.span_le.mpr inSpan)
  rw [defect, spans, finrank_span_finset_eq_card independent]
  have bound := Finset.card_union_le s t
  omega

omit [DecidableEq V] in
theorem toggle_iff_outside_span (s : Finset V) (p : V) :
    (∃ h : V →ₗ[F₂] F₂, h p = 1 ∧ ∀ r ∈ s, h r = 0) ↔
      p ∉ Submodule.span F₂ (s : Set V) := by
  constructor
  · rintro ⟨h, one, rows⟩ mem
    have inside : Submodule.span F₂ (s : Set V) ≤ LinearMap.ker h :=
      Submodule.span_le.mpr (fun r hr => LinearMap.mem_ker.mpr (rows r hr))
    exact one_ne_zero (one.symm.trans (LinearMap.mem_ker.mp (inside mem)))
  · intro outside
    obtain ⟨h, active, zeroRange⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    refine ⟨h, (bit_cases (h p)).resolve_left active, fun r hr => ?_⟩
    have inRange : h r ∈ (Submodule.span F₂ (s : Set V)).map h :=
      Submodule.mem_map.mpr ⟨r, Submodule.subset_span hr, rfl⟩
    rw [zeroRange, Submodule.mem_bot] at inRange
    exact inRange

omit [DecidableEq V] in
/-- A pivot outside the span of the actual forms is free. One branch can
    be fixed immediately via a map that keeps every row value unchanged. -/
theorem choose_free_pivot (f : ClauseSet (F₂ × V)) (s : Rows V) (b : F₂)
    (used : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ s)
    (independent : pivot ∉ Submodule.span F₂ (s : Set (F₂ × V))) :
    (∃ x, Satisfied f x) ↔ ∃ y, Satisfied (substitute b f) y := by
  rw [← branch_exact]
  constructor
  · rintro ⟨x, sat⟩
    obtain ⟨h, one, vanishes⟩ := (toggle_iff_outside_span s pivot).mpr independent
    let adjusted := x + (b - x pivot) • h
    have same (r : F₂ × V) (hr : r ∈ s) : adjusted r = x r := by
      change x r + (b - x pivot) * h r = x r
      rw [vanishes r hr, mul_zero, add_zero]
    refine ⟨adjusted, fun c hc => ?_, ?_⟩
    · obtain ⟨lit, belongs, value⟩ := sat c hc
      exact ⟨lit, belongs, (same lit.1 (used c hc lit belongs)).trans value⟩
    · change x pivot + (b - x pivot) * h pivot = b
      rw [one, mul_one]
      abel
  · rintro ⟨x, sat, _⟩
    exact ⟨x, sat⟩

def binaryTable (x y : V) (allowed : F₂ → F₂ → Bool) : ClauseSet V :=
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (F₂ × F₂)).filterMap fun (u, v) =>
    if allowed u v then none else some [(x, 1 - u), (y, 1 - v)]

private theorem otherBit (a b : F₂) : a ≠ b ↔ a = 1 - b := by
  rcases bit_cases a with h₀ | h₀ <;> rcases bit_cases b with h₁ | h₁ <;> rw [h₀, h₁] <;> decide

omit [AddCommGroup V] [Module F₂ V] [DecidableEq V] in
theorem binaryTable_exact (x y : V) (allowed : F₂ → F₂ → Bool) (values : V → F₂) :
    HoldsBits (binaryTable x y allowed) values ↔ allowed (values x) (values y) = true := by
  have allPairs (a b : F₂) : (a, b) ∈ ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (F₂ × F₂)) := by
    rcases bit_cases a with h₀ | h₀ <;> rcases bit_cases b with h₁ | h₁ <;> simp [h₀, h₁]
  constructor
  · intro sat
    cases decision : allowed (values x) (values y) with
    | true => rfl
    | false =>
      have clauseIn : [(x, 1 - values x), (y, 1 - values y)] ∈ binaryTable x y allowed := by
        exact List.mem_filterMap.mpr ⟨(values x, values y), allPairs _ _, by simp [decision]⟩
      obtain ⟨lit, member, h⟩ := sat _ clauseIn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact False.elim ((otherBit _ _).mpr h rfl)
      · exact False.elim ((otherBit _ _).mpr h rfl)
  · intro yes c hc
    obtain ⟨⟨u, v⟩, _, eq⟩ := List.mem_filterMap.mp hc
    have denied : allowed u v = false := by
      cases b : allowed u v
      · rfl
      · simp [b] at eq
    have cDef : c = [(x, 1 - u), (y, 1 - v)] := by
      simpa [denied, eq_comm] using eq
    rw [cDef]
    by_cases left : values x = u
    · have right : values y ≠ v := fun equal => by rw [← left, ← equal, yes] at denied; contradiction
      exact ⟨(y, 1 - v), by simp, (otherBit _ _).mp right⟩
    · exact ⟨(x, 1 - u), by simp, (otherBit _ _).mp left⟩

omit [AddCommGroup V] [Module F₂ V] [DecidableEq V] in
theorem binaryTable_width (x y : V) (allowed : F₂ → F₂ → Bool) :
    ∀ c ∈ binaryTable x y allowed, c.length ≤ 2 := by
  intro c hc
  obtain ⟨⟨u, v⟩, _, eq⟩ := List.mem_filterMap.mp hc
  cases b : allowed u v
  · simp [b] at eq
    subst c
    simp
  · simp [b] at eq

end AffinePivotDefect

#print axioms AffinePivotDefect.relation_count
#print axioms AffinePivotDefect.affineCNF_iff_bits_and_relations
#print axioms AffinePivotDefect.defect_union_le_of_span
#print axioms AffinePivotDefect.binaryTable_exact
#print axioms AffinePivotDefect.choose_free_pivot
