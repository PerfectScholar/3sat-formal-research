import AffineGateRows

/-! Exact consequence testing for the extracted affine system. -/
namespace AffineRelaxationExact

open Cslib.Logic.PL BinaryRowRemainder AffineGateRows
open AffinePivotDefect (F₂ bit_cases toggle_iff_outside_span)
open BooleanWitnessCircuitCNF (asBit)
open scoped BigOperators

def Accepts {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool) : Prop :=
  ∀ r ∈ extract f, evaluate a r = 0

theorem cnf_accepts {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool) (model : f.eval a = true) :
    Accepts f a := fun _ member => LinearMap.mem_ker.mp
  (extracted_vanishes f a model (inSpan_of_member _ member))

private theorem sum_units {n : Nat} (r : Equation n) :
    r = ∑ j : Coord n, r j • unit j := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ other
    simp [unit, Ne.symm other]
  · simp

private theorem available {n : Nat} (h : Equation n →ₗ[F₂] F₂) (normalized : h (bias n) = 1) :
    ∃ a : Fin n → Bool, evaluate a = h := by
  let a : Fin n → Bool := fun i => decide (h (unit (some i)) = 1)
  refine ⟨a, ?_⟩
  have known (i : Coord n) : encoded a i = h (unit i) := by
    cases i with
    | none => exact normalized.symm
    | some i =>
      rcases bit_cases (h (unit (some i))) with zero | one
      · simp [encoded, a, asBit, zero]
      · simp [encoded, a, asBit, one]
  apply LinearMap.ext
  intro r
  rw [sum_units r]
  simp only [map_sum, map_smul, evaluate_unit, known]

private theorem separates {n : Nat} (rows : List (Equation n)) (q : Equation n)
    (outside : q ∉ spanRows rows) :
    ∃ h : Equation n →ₗ[F₂] F₂, h q = 1 ∧ ∀ r ∈ rows, h r = 0 := by
  classical
  let s := rows.toFinset
  have supports : (s : Set (Equation n)) = {r | r ∈ rows} := by ext r; simp [s]
  have missing : q ∉ Submodule.span F₂ (s : Set (Equation n)) := by
    rw [supports]
    exact outside
  obtain ⟨h, one, zero⟩ := (toggle_iff_outside_span s q).mpr missing
  exact ⟨h, one, fun r h => zero r (List.mem_toFinset.mpr h)⟩

theorem affine_consistency {n : Nat} (f : CNF (Fin n)) :
    (∃ a, Accepts f a) ↔ profile f (bias n) ≠ 0 := by
  constructor
  · rintro ⟨a, model⟩ contradiction
    have fact : spanRows (extract f) ≤ LinearMap.ker (evaluate a) :=
      Submodule.span_le.mpr (fun r h => LinearMap.mem_ker.mpr (model r h))
    have bad := LinearMap.mem_ker.mp (fact ((profile_zero_iff f _).mp contradiction))
    simp [bias, encoded] at bad
  · intro survives
    have notInside : bias n ∉ spanRows (extract f) := fun h => survives ((profile_zero_iff f _).mpr h)
    obtain ⟨h, one, zero⟩ := separates (extract f) (bias n) notInside
    obtain ⟨a, same⟩ := available h one
    exact ⟨a, by intro r member; rw [same]; exact zero r member⟩

theorem affine_entails_iff {n : Nat} (f : CNF (Fin n)) (q : Equation n)
    (consistent : profile f (bias n) ≠ 0) :
    (∀ a, Accepts f a → evaluate a q = 0) ↔ profile f q = 0 := by
  constructor
  · intro entail
    by_contra missing
    obtain ⟨h, counter, vanish⟩ := separates (extract f) q
      (fun inside => missing ((profile_zero_iff f _).mpr inside))
    obtain ⟨a, model⟩ := (affine_consistency f).mpr consistent
    have old := entail a model
    have const : evaluate a (bias n) = 1 := by simp [bias, encoded]
    have witness : ∃ k : Equation n →ₗ[F₂] F₂, k (bias n) = 1 ∧ k q = 1 ∧
        ∀ r ∈ extract f, k r = 0 := by
      rcases bit_cases (h (bias n)) with zero | one
      · refine ⟨h + evaluate a, ?_, ?_, ?_⟩
        · simp [zero, const]
        · simp [counter, old]
        · intro r member
          simp [vanish r member, model r member]
      · exact ⟨h, one, counter, vanish⟩
    obtain ⟨k, normalized, nonzero, kModel⟩ := witness
    obtain ⟨b, eq⟩ := available k normalized
    have bModel : Accepts f b := by intro r member; rw [eq]; exact kModel r member
    have impossible := entail b bModel
    rw [eq, nonzero] at impossible
    exact one_ne_zero impossible
  · intro inside a model
    have vanish : spanRows (extract f) ≤ LinearMap.ker (evaluate a) :=
      Submodule.span_le.mpr (fun r h => LinearMap.mem_ker.mpr (model r h))
    exact LinearMap.mem_ker.mp (vanish ((profile_zero_iff f _).mp inside))

theorem gate_conjunction_exact {n : Nat} (gates : List (Gate n)) (a : Fin n → Bool) :
    Accepts (gates.flatMap clauses) a ↔ CNF.eval a (gates.flatMap clauses) = true := by
  constructor
  · intro relaxed
    rw [CNF.eval_flatMap_eq_true_iff]
    intro g member
    have included : clauses g ⊆ gates.flatMap clauses := fun _ h =>
      List.mem_flatMap.mpr ⟨g, member, h⟩
    exact (evaluate_gate a g).mp
      (relaxed _ (row_of_detected _ g (literal_gate_detected _ g included)))
  · exact cnf_accepts _ _

theorem gate_conjunction_decision {n : Nat} (gates : List (Gate n)) :
    CNF.Satisfiable (gates.flatMap clauses) ↔ profile (gates.flatMap clauses) (bias n) ≠ 0 := by
  rw [← affine_consistency]
  exact exists_congr (fun a => (gate_conjunction_exact gates a).symm)

end AffineRelaxationExact

#print axioms AffineRelaxationExact.affine_consistency
#print axioms AffineRelaxationExact.affine_entails_iff
#print axioms AffineRelaxationExact.gate_conjunction_decision
