import ResidualGuardedParityDelayedSyndromeRigidityExample
import ResidualGuardedParityDelayedSyndromeAffineTableBounds

/-! The family with a full explicit table takes the bounded affine branch. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open AffineRows (Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL

theorem rigid_example_four (n : Nat) :
    let G := localGuards (n+2)
    let fs := RigidExample.board n
    ∃ C, build G (allowance G fs) (SignatureImage.complete G fs) = some C ∧ C.length = 4 := by
  let G := localGuards (n+2)
  let fs := RigidExample.board n
  have positive : 0 < allowance G fs := by unfold allowance; omega
  have productSize : optionProduct (SignatureImage.complete G fs) = 4 := by
    simp [optionProduct,SignatureImage.complete,fs,RigidExample.board,RigidExample.fork,free]
  have nonempty : ∀ f ∈ SignatureImage.complete G fs, 0 < f.2.length := by
    intro f hf
    simp only [SignatureImage.complete,fs,RigidExample.board,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [RigidExample.fork,free]
  have cap : optionProduct (SignatureImage.complete G fs) ≤ allowance G fs := by
    rw [productSize]
    simp [allowance,G,fs,RigidExample.board,RigidExample.fork,localGuards_length]
  obtain ⟨C,returned,count⟩ := build_within_product G _ _ positive nonempty cap
  exact ⟨C,returned,count.trans productSize⟩

theorem rigid_example_symbolic (n : Nat) :
    trySolve (localGuards (n+2)) (RigidExample.board n) = some true := by
  let G := localGuards (n+2)
  let fs := RigidExample.board n
  obtain ⟨C,found,_⟩ := rigid_example_four n
  have witness : ∃ a, Holds fs a ∧ G.Holds a := by
    refine ⟨fun _ => false,?_,?_⟩
    · intro f h
      simp only [fs,RigidExample.board,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> refine ⟨_,List.mem_cons_self,?_⟩ <;>
        simp [AffineSystem.Holds,AffineClauseLearning.pin,AffineEquation.Holds]
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      rfl
  let bit := C.any (fun F => AffineRows.test F (Quotient.decode (G.map AffineEquation.rhs)))
  have returned : trySolve G fs = some bit := by
    unfold trySolve
    rw [found]
    rfl
  rw [returned,(trySolve_exact G fs (RigidExample.board_valid n) returned).mpr witness]

theorem rigid_example_uses_affine_branch (n : Nat) : checkBlock (localGuards (n+2)) (RigidExample.board n) = true := by
  simp only [checkBlock,RigidExample.unchanged,rigid_example_symbolic]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.rigid_example_four
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.rigid_example_uses_affine_branch
