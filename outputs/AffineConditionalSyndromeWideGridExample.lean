import AffineConditionalSyndromeWideGridNative
import AffineConditionalSyndromeCubeProjectionExample
import ResidualClauseCountTradeoff

namespace BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid

open Cslib.Logic.PL CanonicalResidual.WideAuxiliary
open CanonicalResidual.WideAuxiliary.CriticalCore

theorem auxiliary_sqrt_lower {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux target) (distinct : target.Nodup)
    {a : Nat → Bool} (rejects : ¬ target.eval a = true) :
    target.length.sqrt ≤ 2*aux.card+1 := by
  have limit := WideCapacity.auxiliary_quadratic_lower width exact distinct rejects
  by_contra no
  have small : 2*aux.card+2 ≤ target.length.sqrt := by omega
  have both := (Nat.mul_le_mul small small).trans (Nat.sqrt_le target.length)
  rw [pow_two] at limit
  nlinarith

theorem saving_aux_costs_clauses {f : CNF Nat} {aux : Finset Nat} {target : Clause Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux target) (distinct : target.Nodup)
    {a : Nat → Bool} (rejects : ¬ target.eval a = true) (compresses : aux.card+3 < target.length) :
    target.length ≤ f.length := by
  by_contra smaller
  have more := small_clause_count_forces_aux width exact distinct rejects (by omega)
  omega

private def positive (n : Nat) : Clause Nat := (List.range n).map (fun v => (v,true))

private theorem positive_nodup (n : Nat) : (positive n).Nodup :=
  (List.nodup_range).map (fun _ _ eq => congrArg Prod.fst eq)

theorem grid64_sharing :
    (auxiliaries 8 64).card = 34 ∧ (encode (positive 64) 8 64).length = 84 ∧
    (∀ r ∈ encode (positive 64) 8 64, r.length ≤ 3) ∧
    Represents (encode (positive 64) 8 64) (auxiliaries 8 64) (positive 64) := by
  refine ⟨auxiliary_count 8 64,encode_length _ 8 64,encode_width _ 8 64,?_⟩
  apply encode_exact _ _ _ (by simp [positive])
  intro l used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  exact List.mem_range.mp hv

theorem grid64_clause_tradeoff {f : CNF Nat} {aux : Finset Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (exact : Represents f aux (positive 64)) (few : aux.card ≤ 34) : 64 ≤ f.length := by
  have low := saving_aux_costs_clauses (a := fun _ => false) width exact (positive_nodup 64)
    (by decide +kernel) (by simp only [positive,List.length_map,List.length_range]; omega)
  simpa only [positive,List.length_map,List.length_range] using low

private theorem star_hit (a : Nat → Bool) :
    Clause.eval a CubeProjection.starGuard = true ↔
      BlockHit CubeProjection.ports.toFinset (fun _ => true) a := by
  rw [Clause.eval_eq_true_iff]
  simp only [CubeProjection.starGuard,BlockHit,List.mem_toFinset]
  constructor
  · rintro ⟨l,used,yes⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨v,hv,yes⟩
  · rintro ⟨v,hv,yes⟩
    exact ⟨(v,true),List.mem_map_of_mem hv,yes⟩

theorem star_aux_exact :
    Represents CubeProjection.star ({0,1,2} : Finset Nat) CubeProjection.starGuard := by
  intro a
  have distinct : CubeProjection.Distinct CubeProjection.starEnds := by
    simp [CubeProjection.Distinct,CubeProjection.starEnds]
  have first := CubeProjection.project_exact distinct CubeProjection.star_width a
  have fixed (v : Nat) :
      v ∈ CubeProjection.names CubeProjection.starEnds ↔ v ∈ ({0,1,2} : Finset Nat) := by
    simp [CubeProjection.names,CubeProjection.starEnds]
  rw [star_hit,BlockHit]
  simpa only [ExtendsBy,fixed,List.mem_toFinset] using first.symm.trans (CubeProjection.star_project a)

theorem star_aux_minimal {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux CubeProjection.starGuard)
    (outside : Disjoint CubeProjection.ports.toFinset aux) : 3 ≤ aux.card :=
  signed_block_needs_three (by decide) outside (fun a => (exact a).trans (star_hit a)) width

theorem eight_aux_minimal {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux Tradeoff.boundary)
    (outside : Disjoint (List.range' 4 8).toFinset aux) : 4 ≤ aux.card := by
  have block (a : Nat → Bool) :
      Tradeoff.boundary.eval a = true ↔ BlockHit (List.range' 4 8).toFinset (fun _ => true) a := by
    rw [Clause.eval_eq_true_iff]
    simp only [Tradeoff.boundary,BlockHit,List.mem_toFinset,List.mem_range'_1]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      have small := List.mem_range.mp hi
      exact ⟨i+4,by omega,yes⟩
    · rintro ⟨v,hv,yes⟩
      refine ⟨(v,true),List.mem_map.mpr ⟨v-4,List.mem_range.mpr (by omega),?_⟩,yes⟩
      congr 1
      omega
  exact WideCapacity.signed_seven_needs_four (by decide) outside
    (fun a => (exact a).trans (block a)) width

theorem eight_aux_attained :
    Tradeoff.auxiliary.card = 4 ∧ (∀ r ∈ Tradeoff.encoded, r.length ≤ 3) ∧
      Represents Tradeoff.encoded Tradeoff.auxiliary Tradeoff.boundary :=
  ⟨Tradeoff.four_aux_eight_attained.1,Tradeoff.four_aux_eight_attained.2.2⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid
