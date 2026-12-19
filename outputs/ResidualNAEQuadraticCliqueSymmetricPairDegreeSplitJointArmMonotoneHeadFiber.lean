import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem patch_pair_antitone (rs : Ramps) {w x y : Int} (positive : 0≤w) (order : x≤y) :
    patchPairValue rs w y≤patchPairValue rs w x := by
  by_cases same : x=y
  · simp [same]
  · have length : 0<y+w-x := by omega
    have left := signed_profile_concave rs (show x≤x+w by omega) (show x+w≤y+w by omega)
    have right := signed_profile_concave rs (show x≤y by omega) (show y≤y+w by omega)
    have mul : (y+w-x)*(signedProfile rs x+signedProfile rs (y+w))≤
        (y+w-x)*(signedProfile rs (x+w)+signedProfile rs y) := by
      linarith only [left,right]
    have bound := le_of_mul_le_mul_left mul length
    unfold patchPairValue
    rw [add_comm w y,add_comm w x]
    omega

theorem patch_pair_neg_both (rs : Ramps) (w x : Int) :
    patchPairValue rs (-w) (-x)=patchPairValue rs w x := by
  unfold patchPairValue
  rw [← neg_add,signed_profile_even,signed_profile_even,signed_profile_even]

theorem patch_pair_monotone (rs : Ramps) {w x y : Int} (negative : w≤0) (order : x≤y) :
    patchPairValue rs w x≤patchPairValue rs w y := by
  have bound := patch_pair_antitone rs (w:=-w) (x:=-y) (y:=-x) (by omega) (by omega)
  simpa only [patch_pair_neg_both] using bound

theorem patch_pair_constant_between {rs : Ramps} {w lo hi x q : Int}
    (lower : lo≤x) (upper : x≤hi)
    (left : patchPairValue rs w lo=q) (right : patchPairValue rs w hi=q) :
    patchPairValue rs w x=q := by
  by_cases positive : 0≤w
  · have a := patch_pair_antitone rs positive lower
    have b := patch_pair_antitone rs positive upper
    omega
  · have a := patch_pair_monotone rs (show w≤0 by omega) lower
    have b := patch_pair_monotone rs (show w≤0 by omega) upper
    omega

def constantHeadRowCheck (rs : Ramps) (w : Int) (row : Int×Option ScoreRange) : Bool :=
  match row.2 with
  | none => true
  | some range => headGraphEnds rs w (0,row.1) range

theorem constant_head_row_exact {rs : Ramps} {w q : Int} {range : Option ScoreRange} {P : Int→Prop}
    (bounds : RangeExact P range) :
    constantHeadRowCheck rs w (q,range)=true↔∀ x,P x→patchPairValue rs w x=q := by
  cases range with
  | none =>
    exact ⟨fun _ x hx=>False.elim (bounds x hx),fun _=>rfl⟩
  | some r =>
    simp only [constantHeadRowCheck,headGraphEnds,headGraphPoint,affineAt,zero_mul,zero_add,
      Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨left,right⟩ x hx
      have limits := bounds.2.2 x hx
      exact patch_pair_constant_between limits.1 limits.2 left right
    · intro all
      exact ⟨all r.1 bounds.1,all r.2 bounds.2.1⟩

theorem constant_head_table_exact {rs : Ramps} {w : Int} {vs : List JointPoint}
    {cap : Nat} {table : ScoreRangeTable}
    (first : cappedScoreRun cap (parallelVectors 0 vs)=some table) :
    table.all (constantHeadRowCheck rs w)=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors 0 vs
  rw [List.all_eq_true]
  constructor
  · intro all p hp
    have actual : pointScore pv p.2 p.1 := by
      apply (parallel_point_score 0 vs p.2 p.1).mpr
      simpa using hp
    obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap pv first p.2 (point_score_key pv actual)
    have rng := capped_score_run_exact cap pv first row.1
    rw [capped_score_row_lookup cap pv first mem] at rng
    have check := (constant_head_row_exact (rs:=rs) (w:=w) rng).mp (all row mem)
    rw [← key] at actual
    rw [← key]
    exact check _ actual
  · intro fit row mem
    have rng := capped_score_run_exact cap pv first row.1
    rw [capped_score_row_lookup cap pv first mem] at rng
    apply (constant_head_row_exact rng).mpr
    intro x hx
    have original := (parallel_point_score 0 vs row.1 x).mp hx
    have atPoint : (x,row.1)∈jointSupport vs := by simpa using original
    exact fit (x,row.1) atPoint

#print axioms patch_pair_antitone
#print axioms patch_pair_monotone
#print axioms constant_head_row_exact
#print axioms constant_head_table_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
