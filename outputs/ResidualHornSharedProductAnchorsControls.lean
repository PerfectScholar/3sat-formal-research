import ResidualHornSharedProductAnchorsNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseLearning (pin)
open SharedJoinHardness (Frames)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (twist twist_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

set_option maxHeartbeats 4100000
set_option maxRecDepth 31000

private def priorHole : Frames :=
  ([[(4,true),(0,true)],[(4,true),(3,false)],[(1,false),(4,false)],[(1,true),(3,false)],
    [(2,false),(3,true)],[(1,true),(2,true)]], [⟨[0,2,4],false⟩])

theorem anchor_refutes_prior_fixed_point :
    ProductClosure.solve priorHole = none ∧
    XORSAT.solve (branch (prepare priorHole) (ProductClosure.close priorHole) 0 false) = false ∧
    XORSAT.solve (branch (prepare priorHole) (ProductClosure.close priorHole) 0 true) = false ∧
    solve priorHole = some false := by
  have left : XORSAT.solve (branch (prepare priorHole) (ProductClosure.close priorHole) 0 false) = false := by
    decide +kernel
  have right : XORSAT.solve (branch (prepare priorHole) (ProductClosure.close priorHole) 0 true) = false := by
    decide +kernel
  refine ⟨by decide +kernel,left,right,?_⟩
  have dead (G : Equations) (failed : XORSAT.solve G = false) : Nested Envelope.impossible G := by
    intro a on
    have yes := (XORSAT.solve_eq_true_iff G).mpr ⟨a,on⟩
    exact (Bool.false_ne_true (failed.symm.trans yes)).elim
  have joined := (atAnchor_strongest (prepare priorHole) (ProductClosure.close priorHole) 0
    Envelope.impossible).mpr ⟨dead _ left,dead _ right⟩
  have present : 0 ∈ coordinateNames priorHole := by decide
  have rejected : ¬ XORSAT.solve (refineBoard priorHole) = true := by
    intro h
    obtain ⟨a,on⟩ := (XORSAT.solve_eq_true_iff _).mp h
    exact Envelope.impossible_never a (joined a (refine_keeps_anchors priorHole present a on))
  have thin : priorHole.1.all binaryCheck = true := by decide
  simp [solve,decideAt,rejected,thin]

private def bothLive : Frames :=
  ([[(2,false),(3,false)],[(3,true),(1,false)],[(1,false),(2,false)],[(0,true),(1,false)],[(1,true),(0,false)]],
   [⟨[0,2,3],false⟩])

private def learnedZero := pin (single 2,false)

theorem two_live_branches_learn_one_law :
    let initial := ProductClosure.close bothLive
    let ctx := prepare bothLive
    XORSAT.solve (branch ctx initial 0 false) = true ∧
    XORSAT.solve (branch ctx initial 0 true) = true ∧
    AffineWidthTwo.implies (initial,learnedZero) = false ∧
    AffineWidthTwo.implies (atAnchor ctx initial 0,learnedZero) = true := by
  let initial := ProductClosure.close bothLive
  let ctx := prepare bothLive
  have alive0 : XORSAT.solve (branch (prepare bothLive) (ProductClosure.close bothLive) 0 false) = true := by
    decide +kernel
  have alive1 : XORSAT.solve (branch (prepare bothLive) (ProductClosure.close bothLive) 0 true) = true := by
    decide +kernel
  have newLaw : AffineWidthTwo.implies (ProductClosure.close bothLive,learnedZero) = false := by decide +kernel
  refine ⟨alive0,alive1,newLaw,?_⟩
  have branchLaw (b : Bool) : AffineWidthTwo.implies (branch ctx initial 0 b,learnedZero) = true := by
    change AffineWidthTwo.implies (branch (prepare bothLive) (ProductClosure.close bothLive) 0 b,learnedZero) = true
    cases b <;> decide +kernel
  have withLaw (b : Bool) : Nested [learnedZero] (branch ctx initial 0 b) :=
    fun a ha e he => (List.mem_singleton.mp he).symm ▸ (AffineWidthTwo.implies_exact ..).mp (branchLaw b) a ha
  have retained := (atAnchor_strongest ctx initial 0 [learnedZero]).mpr ⟨withLaw false,withLaw true⟩
  exact (AffineWidthTwo.implies_exact ..).mpr (fun a ha => retained a ha _ (by simp))

private def oneBinary : Frames := ([[(0,false),(1,false)]],[])

private def baseWord : Assignment := fun _ => false
private def firstWord : Assignment := fun v => v == 0
private def secondWord : Assignment := fun v => v == 1

private def inconsistentWord : Assignment := twist (moments baseWord) (moments firstWord) (moments secondWord)

private theorem oneBinary_moment (a : Assignment) (ordinary : oneBinary.1.eval a = true) :
    (refineBoard oneBinary).Holds (moments a) := by
  have thin : Thin oneBinary.1 := by simp [oneBinary,Thin]
  have initial : (ProductClosure.close oneBinary).Holds (moments a) := by
    apply ProductClosure.finish_preserves
    refine ⟨lift_sound thin ordinary (fun _ h => nomatch h),?_⟩
    intro uv _
    simp [ProductClosure.genuine,ProductClosure.read,moments_single,moments_product,Bool.mul_eq_and]
  exact iterate_preserves (fun _ h => pair_scope h) _ initial (moments_coupled _ a)

private theorem oneBinary_tight_branch (b : Bool) :
    ProductClosure.tight (branch (prepare oneBinary) (ProductClosure.close oneBinary) 0 b)
      (prepare oneBinary).2.1 = true := by
  apply (ProductClosure.tight_exact ..).mpr
  intro a on uv used
  have pair : uv = (0,1) := by
    have computed : (prepare oneBinary).2.1 = [(0,1)] := by decide +kernel
    exact List.mem_singleton.mp (computed ▸ used)
  subst uv
  have root : (pins (coordinateNames oneBinary) 0 b ++ ProductClosure.close oneBinary).Holds a :=
    ProductClosure.install_base on
  have restrictions := ((AffineRelativeBasis.holds_append ..).mp root).1
  obtain ⟨chosen,cross⟩ := (pins_exact ..).mp restrictions
  have earlier := cross 1 (by decide)
  simp [ProductClosure.genuine,ProductClosure.read,chosen,earlier]

theorem affine_hull_can_restore_inconsistent_products :
    let initial := ProductClosure.close oneBinary
    let ctx := prepare oneBinary
    ProductClosure.tight (branch ctx initial 0 false) ctx.2.1 = true ∧
    ProductClosure.tight (branch ctx initial 0 true) ctx.2.1 = true ∧
    (refineBoard oneBinary).Holds inconsistentWord ∧
    ¬ Coupled (coordinateNames oneBinary) inconsistentWord ∧ solve oneBinary = none := by
  have on : (refineBoard oneBinary).Holds inconsistentWord :=
    twist_holds (oneBinary_moment baseWord (by decide)) (oneBinary_moment firstWord (by decide))
      (oneBinary_moment secondWord (by decide))
  have bad : ¬ Coupled (coordinateNames oneBinary) inconsistentWord := by
    intro h
    exact (by decide : inconsistentWord (product 0 1) ≠ inconsistentWord (single 0) * inconsistentWord (single 1))
      (h 0 (by decide) 1 (by decide))
  refine ⟨oneBinary_tight_branch false,oneBinary_tight_branch true,on,bad,?_⟩
  have live := (XORSAT.solve_eq_true_iff (refineBoard oneBinary)).mpr ⟨inconsistentWord,on⟩
  have loose : ¬ ProductClosure.tight (refineBoard oneBinary) (prepare oneBinary).2.1 = true := by
    intro certified
    exact bad (ProductClosure.all_products ((ProductClosure.tight_exact ..).mp certified _ on))
  have thin : oneBinary.1.all binaryCheck = true := by decide
  simp [solve,decideAt,thin,live,loose]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors
