import ResidualPhaseSparseResolutionNative
import ResidualPhaseNeighbourhoodNormalizedLower

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture

open Cslib.Logic.PL Turing.MultiTapeTM
open SinglePairPivot (rowCount)
open NormalizedLower (gadget formula pivots input compact)

private theorem count_gadget (i j : Nat) (b : Bool) :
    rowCount (gadget j) (3*i,b) = if i = j then 1 else 0 := by
  have one : 3*i ≠ 3*j+1 := by omega
  have two : 3*i ≠ 3*j+2 := by omega
  by_cases same : i = j
  · subst j
    cases b <;> simp [gadget,rowCount]
  · have away : 3*i ≠ 3*j := by omega
    cases b <;> simp [gadget,rowCount,one,two,away,same]

private theorem count_formula (i k : Nat) (b : Bool) :
    rowCount (formula k) (3*i,b) = if i < k then 1 else 0 := by
  induction k with
  | zero => simp [formula,rowCount]
  | succ k ih =>
    change rowCount (gadget k ++ formula k) (3*i,b) = _
    have plus : rowCount (gadget k ++ formula k) (3*i,b) =
        rowCount (gadget k) (3*i,b) + rowCount (formula k) (3*i,b) := by
      simp only [rowCount,List.countP_append]
    rw [plus,count_gadget,ih]
    by_cases same : i = k <;> by_cases small : i < k <;> by_cases next : i < k+1 <;>
      simp [same,small,next] <;> omega

private theorem binary_sparse (i k : Nat) : SparseFor (input k) (3*i) := by
  refine ⟨NormalizedLower.ready k (3*i),?_⟩
  intro g hg f hf b
  change g ∈ [([formula k],[[]])] at hg
  obtain rfl := List.mem_singleton.mp hg
  change f ∈ [formula k] at hf
  obtain rfl := List.mem_singleton.mp hf
  change rowCount (formula k) (3*i,b) ≤ 1
  rw [count_formula]
  split <;> omega

private theorem scheduled_pivot {k v : Nat} (hv : v ∈ pivots k) : ∃ i, v = 3*i := by
  induction k with
  | zero => simp [pivots] at hv
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | tail
    · exact ⟨k,rfl⟩
    · exact ih tail

theorem binary_sparse_one (k : Nat) : leftCount (run (input k) (pivots k)) = 1 := by
  rw [run_leftCount]
  rfl

theorem binary_sparse_exact (k : Nat) (a : Nat → Bool) :
    eval (run (input k) (pivots k)) a = (compact k).eval a := by
  have ready : ∀ v ∈ pivots k, SparseFor (input k) v := by
    intro v hv
    obtain ⟨i,rfl⟩ := scheduled_pivot hv
    exact binary_sparse i k
  apply Bool.eq_iff_iff.mpr
  rw [run_exact _ _ ready,← NormalizedLower.compact_exact k a]
  exact (runNormalized_exact _ _ (fun v _ => NormalizedLower.ready k v) a).symm

theorem binary_auto_removes (k : Nat) {v : Nat} (hv : v ∈ pivots k) :
    v ∉ leftNames (prepare (input k)) := by
  obtain ⟨i,rfl⟩ := scheduled_pivot hv
  exact prepare_removes (binary_sparse i k)

private def sharedHeader : Split :=
  (([[(0,true),(1048576,true)]],[]),[([[[(0,false),(1,true)]],[[(0,false),(2,true)]]],[[]])])

theorem common_header_can_grow : admissible (sharedHeader,0) = true ∧
    (encSplit sharedHeader).length < (encSplit (resolve (sharedHeader,0))).length := by decide +kernel

private def signs : List Bool := [false,true]

private def dense : Split :=
  (([],[]),[([signs.flatMap fun b => signs.flatMap fun c => signs.map fun d => [(0,b),(1,c),(2,d)]],[[]])])

theorem dense_refuses : leftNames dense ≠ [] ∧ pick dense = none := by decide +kernel

end CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture.binary_sparse_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture.binary_auto_removes
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture.common_header_can_grow
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.Fixture.dense_refuses
