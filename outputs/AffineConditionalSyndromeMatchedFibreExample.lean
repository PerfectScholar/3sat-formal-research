import AffineConditionalSyndromeMatchedFibreNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffinePropagationBarrier (admissible admissible_iff)
open scoped BigOperators

def ring (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(i,true),((i+1)%n,true)]

theorem ring_representatives (n : Nat) : HasRepresentatives (ring n) := by
  refine ⟨fun i => i.val,fun _ _ eq => Fin.ext eq,?_⟩
  intro i
  simp [ring]

theorem ring_admissible (n : Nat) : admissible (ring n) = true := by
  rw [admissible_iff]
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  simp

theorem ring_recognizes (n : Nat) : recognizes (ring n) = true :=
  Bool.and_eq_true_iff.mpr ⟨ring_admissible n,(matched_exact _).mpr (ring_representatives n)⟩

theorem ring_full (n : Nat) (z : Word (Occurrence.marks (ring n)).length) :
    z ∈ choices (Occurrence.marks (ring n)).length
      (Occurrence.variableBlocks (ring n) ++ Occurrence.clauseBlocks (ring n)) :=
  recognizes_full (ring_recognizes n) z

theorem ring_cap_zero (n : Nat) : probeMatchedCap 0 (ring n) = some true := by
  simp [probeMatchedCap,ring_recognizes]

theorem ring_five_gap : FiberMass.probeForestCap 0 (ring 5) = none ∧
    probeMatchedCap 0 (ring 5) = some true :=
  ⟨by decide +kernel,ring_cap_zero 5⟩

theorem ordered_quarter_barrier (n : Nat) (hn : 5 ≤ n) (deduction : Fin n → Nat)
    (noFirst : deduction ⟨0,by omega⟩ = 0) (bounded : ∀ i,deduction i ≤ 1) :
    16 + (∑ i,deduction i) ≤ 4*n := by
  let first : Fin n := ⟨0,by omega⟩
  have member : first ∈ Finset.univ := Finset.mem_univ first
  have split := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) deduction member
  let tail := (Finset.univ : Finset (Fin n)).erase first
  have credit : (∑ i ∈ tail,deduction i) ≤ ∑ _i ∈ tail,(1 : Nat) :=
    Finset.sum_le_sum fun i _ => bounded i
  have zero : deduction first = 0 := noFirst
  have cardinality : tail.card + 1 = n := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_erase_add_one member
  rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one] at credit
  change deduction first + (∑ i ∈ tail,deduction i) = ∑ i,deduction i at split
  omega

def repeated : CNF Nat := List.replicate 4 [(0,true),(1,true),(2,true)]

theorem repeated_gap : matched repeated = false ∧ repeated ∈ ThreeSAT := by
  refine ⟨by decide +kernel,?_⟩
  refine ⟨?_,⟨fun _ => true,?_⟩⟩
  · intro c hc
    obtain rfl := (List.mem_replicate.mp hc).2
    decide
  · decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre
