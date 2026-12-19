import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetAffineComplete
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredPatch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem centered_grid_hull_affine {rs : Ramps} {r n K : Nat} (fit : CenteredFit rs r n K)
    (d : GridRow) (rows : GridRows)
    (coarse : baseRadius (gridCoarse (d::rows))≤n)
    (fine : baseRadius (gridFine (d::rows))≤r)
    (f : Int→Int) (same : ∀ e∈rows,f (joinGridRow r e).2=e.2.1)
    (unique : ((gridJoined r rows).map Prod.fst).Nodup) :
    FiberHullAffine rs (joinGridRow r d) f (gridJoined r rows) := by
  have keyRows : transformedRows f (gridJoined r rows)=gridCoarse rows := by
    unfold transformedRows gridJoined gridCoarse
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    change (e.1,f (joinGridRow r e).2)=(e.1,e.2.1)
    rw [same e he]
  have cR : d.2.1.natAbs+baseRadius (gridCoarse rows)≤n := coarse
  have fR : d.2.2.natAbs+baseRadius (gridFine rows)≤r := fine
  intro q a b ha hb ordered
  have actual (h : Int) (hit : pointScore (customOriginalVectors f (gridJoined r rows)) q h) :
      q.natAbs≤baseRadius (gridCoarse rows) ∧ (h-2*(r:Int)*q).natAbs≤baseRadius (gridFine rows) := by
    obtain ⟨s,valid,k,read⟩ := custom_original_realized f _ unique hit
    rw [keyRows] at k
    have eq := grid_fields r rows s
    rw [← read,← k] at eq
    have coarseBound := field_radius (gridCoarse rows) s valid
    have fineBound := field_radius (gridFine rows) s valid
    rw [← k] at coarseBound
    rw [show h-2*(r:Int)*q=fieldRows (gridFine rows) s by linarith only [eq]]
    exact ⟨coarseBound,fineBound⟩
  have aBound := actual a ha
  have bBound := actual b hb
  refine ⟨(-(K:Int)*d.2.1,-(K:Int)*q*d.2.2),?_⟩
  intro h lo hi
  let z := h-2*(r:Int)*q
  have zBound : z.natAbs≤baseRadius (gridFine rows) := by
    unfold z
    omega
  have qBound : q.natAbs≤n := by omega
  have dc : d.2.1.natAbs≤n := by omega
  have df : d.2.2.natAbs≤r := by omega
  have combinedC : (d.2.1+q).natAbs≤n := by
    have tri := Int.natAbs_add_le d.2.1 q
    omega
  have combinedF : (d.2.2+z).natAbs≤r := by
    have tri := Int.natAbs_add_le d.2.2 z
    omega
  have base := fit q z qBound (by omega)
  have head := fit d.2.1 d.2.2 dc df
  have both := fit (d.2.1+q) (d.2.2+z) combinedC combinedF
  unfold patchPairValue affineAt joinGridRow
  rw [show 2*(r:Int)*d.2.1+d.2.2+h=2*(r:Int)*(d.2.1+q)+(d.2.2+z) by unfold z; ring,
    show h=2*(r:Int)*q+z by unfold z; ring,both,head,base]
  ring

theorem centered_grid_offset_head_complete {rs : Ramps} {r n K : Nat} (fit : CenteredFit rs r n K)
    (positive : 0<r) {ramp : Ramp} (mem : ramp∈rs) (mass : 0<ramp.2) (below : ramp.1≤2*r)
    (d : GridRow) (rows : GridRows)
    (coarse : baseRadius (gridCoarse (d::rows))≤n)
    (fine : baseRadius (gridFine (d::rows))≤r)
    (halfOpen : ∀ e∈rows, -(r:Int)≤e.2.2 ∧ e.2.2<(r:Int))
    (unique : ((gridJoined r (d::rows)).map Prod.fst).Nodup) :
    offsetHeadSearch rs (joinGridRow r d) (2*r) (gridJoined r rows)=some true := by
  let f := offsetCoeff (2*r) r
  have inside : r<2*r := by omega
  have same : ∀ e∈rows,f (joinGridRow r e).2=e.2.1 := by
    intro e he
    have h := halfOpen e he
    unfold f offsetCoeff joinGridRow
    apply (Int.ediv_eq_iff_of_pos (by omega : 0<((2*r:Nat):Int))).mpr
    push_cast
    constructor <;> nlinarith only [h.1,h.2]
  change ((joinGridRow r d).1::(gridJoined r rows).map Prod.fst).Nodup at unique
  obtain ⟨away,tailUnique⟩ := List.nodup_cons.mp unique
  have fullFit := centered_grid_sample_fit fit (d::rows) coarse fine
  change SampleFits rs (joinGridRow r d::gridJoined r rows) at fullFit
  obtain ⟨tailFit,headFit⟩ := (sample_head_fit away).mp fullFit
  have hull := centered_grid_hull_affine fit d rows coarse fine f same tailUnique
  have width : (fieldValues ((customOriginalVectors f (gridJoined r rows)).map Prod.fst)).length≤
      coarseHeadCap rs (gridJoined r rows) := by
    rw [customOriginalVectors,paired_keys]
    exact offset_coarse_width mem mass (2*r) r (by omega) below inside tailFit tailUnique
  exact offset_head_search_complete inside tailUnique
    (custom_head_affine_complete tailUnique headFit width hull)

#print axioms centered_grid_hull_affine
#print axioms centered_grid_offset_head_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
