import ResidualComponentCutSignedQuotientNative
import ResidualComponentCutLocalClosureExamples

namespace CanonicalResidual.ComponentCutSignedQuotient.Examples

open Cslib.Logic.PL
open SemanticSupport
open PinSummary.ExteriorScope
open ProjectionWidth.NarrowAffine (narrow narrow_mem)

private def sameBits : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,true),(2,true)]]

private def oppositeBits : CNF Nat :=
  [[(0,true),(1,true)],[(0,false),(1,false)],[(0,true),(1,true),(2,true)]]

private def equalityBoard : CNF Nat :=
  [0,1,2].flatMap fun u => [0,1,2].flatMap fun v =>
    [[(u,false),(v,true)],[(v,true),(u,false)]]

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem opposite_alias_erases_the_shared_row :
    (BinaryQuotient.prepare sameBits).length = 1 ∧
    (BinaryQuotient.prepare sameBits).numVars = 2 ∧
    BinaryQuotient.prepare oppositeBits = [] := by decide +kernel

theorem decisions_on_empty_and_conflict :
    run 0 [] = some true ∧ run 0 [[]] = some false := by decide +kernel

theorem quotient_moves_a_local_fixed_point :
    ComponentCutLocalClosure.Fixed equalityBoard ∧
      afterLocal (equalityBoard,BinaryQuotient.edges equalityBoard) = (false,[]) := by
  have width : ComponentCutLocalClosure.widthCheck equalityBoard = true := by decide +kernel
  have noPivot : BoundedPivot.pick equalityBoard = none := by decide +kernel
  have closed : (narrow equalityBoard).all (equalityBoard.contains) = true := by
    decide +kernel
  let p := GuardResolutionChains.prepare equalityBoard
  have everyRound (i : Nat) : GuardResolutionChains.atRound p i ⊆ equalityBoard := by
    induction i with
    | zero => simp [GuardResolutionChains.atRound]
    | succ i ih =>
      intro r used
      change r ∈ (GuardResolutionChains.step p)^[i+1] [] at used
      rw [Function.iterate_succ_apply'] at used
      have seen := List.contains_iff_mem.mp (List.mem_filter.mp used).2
      rcases List.mem_append.mp seen with old | new
      · exact ih old
      · obtain ⟨l,hl,m,hm,pair⟩ := narrow_mem.mp new
        have origin (c : Clause Nat) (yes : c ∈ p.1 ++ GuardResolutionChains.atRound p i) :
            c ∈ equalityBoard := (List.mem_append.mp yes).elim id (fun hj => ih hj)
        exact List.contains_iff_mem.mp
          (List.all_eq_true.mp closed _ (narrow_mem.mpr ⟨l,origin l hl,m,origin m hm,pair⟩))
  have stays : GuardResolutionChains.close p ⊆ equalityBoard := by
    rw [GuardResolutionChains.close,GuardResolutionChains.settle_eq]
    exact everyRound p.2.length
  refine ⟨⟨(ComponentCutLocalClosure.widthCheck_iff _).mp width,fun r hr => ?_,noPivot⟩,?_⟩
  · rcases List.mem_append.mp (List.mem_dedup.mp hr) with prior | new
    · exact prior
    · exact stays (List.mem_filter.mp new).1
  · decide +kernel

theorem fano_unchanged_and_undecided :
    prepare NAE.fano = NAE.fano ∧ run 1 NAE.fano = none := by
  have localSame := ComponentCutLocalClosure.Examples.fano_unchanged_and_undecided.1
  have given : ComponentCutLocalClosure.start NAE.fano = (false,NAE.fano) := by decide +kernel
  have empty : BinaryQuotient.edges NAE.fano = [] := by decide +kernel
  have pick : step (ComponentCutLocalClosure.start NAE.fano) = (true,NAE.fano) := by
    rw [step_no_edge (by simp [given]) (by rw [given,localSame]; exact empty),given,localSame]
  have same : prepare NAE.fano = NAE.fano := by
    unfold prepare prepareState
    rw [Function.iterate_succ_apply,pick,Function.iterate_fixed (step_stopped rfl)]
  refine ⟨same,?_⟩
  simpa [run,same,ComponentCutLocalClosure.run,localSame] using
    ComponentCutLocalClosure.Examples.fano_unchanged_and_undecided.2

end CanonicalResidual.ComponentCutSignedQuotient.Examples
