import ResidualHornSharedProductBranchReplayNative
import ResidualHornSharedProductAnchorsControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedClosure (Blocks boardModel eligible)
open SharedJoinHardness (Frames Joint summarize)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (twist twist_holds)

set_option maxHeartbeats 8500000
set_option maxRecDepth 30000

private def oneClause : Frames := ([[(0,false),(1,false)]],[])

theorem before_hull_recovers_sat :
    ProductAnchors.solve oneClause = none ∧ frameHit oneClause = true ∧ solve oneClause = some true := by
  have older : ProductAnchors.solve oneClause = none :=
    ProductAnchors.affine_hull_can_restore_inconsistent_products.2.2.2.2
  have replayed : frameHit oneClause = true := by decide +kernel
  exact ⟨older,replayed,by simp [solve,replayed]⟩

private def originalBlocks : Blocks :=
  [([⟨[0,1,2],false⟩],[]),([⟨[0,3],true⟩],[[(3,false),(1,true)],[(2,false),(2,true)]])]

theorem replays_original_blocks : ProductAnchors.run originalBlocks = none ∧
    newBlockHit originalBlocks = true ∧ run originalBlocks = some true := by
  have earlier : SharedAffine.run 1 originalBlocks = none := by decide +kernel
  have shaped : originalBlocks.all (eligible 1) = true := by decide
  have replayed : blockHit originalBlocks = true := by decide +kernel
  have sound : ∃ a, boardModel originalBlocks a := blockHit_sound shaped replayed
  have noRefutation : ProductAnchors.solve (summarize originalBlocks) ≠ some false := by
    intro h
    exact Bool.false_ne_true ((ProductAnchors.solve_exact h).mpr
      (SharedQuadratic.summary_sound (List.all_eq_true.mp shaped) sound))
  have hit : newBlockHit originalBlocks = true := by simp [newBlockHit,shaped,replayed]
  exact ⟨by simp [ProductAnchors.run,earlier,shaped,ProductAnchors.refutation,noRefutation],
    hit,by simp [run,hit]⟩

private def twoClauses : Frames := ([[(0,true),(1,true)],[(2,true),(3,true)]],[])

private def a : Assignment := fun v => v == 0 || v == 1 || v == 2
private def b : Assignment := fun v => v == 0 || v == 2
private def c : Assignment := fun v => v == 1 || v == 2

private def extra := twist (moments a) (moments b) (moments c)

private theorem moment_on_refined {z : Assignment} (valid : twoClauses.1.eval z = true) :
    (ProductAnchors.refineBoard twoClauses).Holds (moments z) := by
  have thin : Thin twoClauses.1 := by simp [twoClauses,Thin]
  have initial : (ProductClosure.close twoClauses).Holds (moments z) := by
    apply ProductClosure.finish_preserves
    refine ⟨lift_sound thin valid (fun _ h => nomatch h),?_⟩
    intro uv _
    simp [ProductClosure.genuine,ProductClosure.read,moments_single,moments_product,Bool.mul_eq_and]
  exact ProductAnchors.iterate_preserves (fun _ h => ProductAnchors.pair_scope h) _ initial (moments_coupled _ z)

private theorem twoClauses_anchor_declines : ProductAnchors.solve twoClauses = none := by
  have on : (ProductAnchors.refineBoard twoClauses).Holds extra :=
    twist_holds (moment_on_refined (z := a) (by decide)) (moment_on_refined (z := b) (by decide))
      (moment_on_refined (z := c) (by decide))
  have bad : ¬ Coupled (coordinateNames twoClauses) extra := by
    intro h
    exact (by decide : extra (product 0 1) ≠ extra (single 0) * extra (single 1))
      (h 0 (by decide) 1 (by decide))
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨extra,on⟩
  have loose : ¬ ProductClosure.tight (ProductAnchors.refineBoard twoClauses) (ProductAnchors.prepare twoClauses).2.1 = true := by
    intro tight
    exact bad (ProductClosure.all_products ((ProductClosure.tight_exact ..).mp tight _ on))
  have thin : twoClauses.1.all binaryCheck = true := by decide
  simp [ProductAnchors.solve,ProductAnchors.decideAt,thin,live,loose]

theorem one_sample_per_branch_can_miss_sat :
    Joint twoClauses ∧ frameHit twoClauses = false ∧ solve twoClauses = none := by
  have rejected : frameHit twoClauses = false := by decide +kernel
  exact ⟨⟨a,by decide,fun _ h => nomatch h⟩,rejected,by simp [solve,rejected,twoClauses_anchor_declines]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay
