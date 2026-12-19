import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketProxyCollision
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadAffineInterval

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def gridFiberVectors (rows : GridRows) : List JointPoint := rows.map Prod.snd

def profileHullUnbroken (rs : Ramps) (lo hi : Int) : Bool :=
  rs.all fun r=>decide (¬(lo< -(r.1:Int) ∧ -(r.1:Int)<hi) ∧
    ¬(lo<(r.1:Int) ∧ (r.1:Int)<hi))

def fineHullRowCheck (rs : Ramps) (row : Int×Option ScoreRange) : Bool :=
  match row.2 with
  | none=>true
  | some range=>profileHullUnbroken rs (row.1+range.1) (row.1+range.2)

def fineHullCheck (rs : Ramps) (cap : Nat) (rows : GridRows) : Option Bool :=
  (cappedScoreRun cap (gridFiberVectors rows)).map fun tab=>tab.all (fineHullRowCheck rs)

theorem unbroken_fine_hull_interpolation {rs : Ramps} {q lo hi z : Int}
    (pass : profileHullUnbroken rs (q+lo) (q+hi)=true) (low : lo≤z) (high : z≤hi) :
    (hi-lo)*signedProfile rs (q+z)=
      (hi-z)*signedProfile rs (q+lo)+(z-lo)*signedProfile rs (q+hi) := by
  have knots : ∀ r∈rs, ¬(q+lo< -(r.1:Int) ∧ -(r.1:Int)<q+hi) ∧
      ¬(q+lo<(r.1:Int) ∧ (r.1:Int)<q+hi) := fun r hr=>
    of_decide_eq_true (List.all_eq_true.mp pass r hr)
  have line := signed_profile_between_knots rs (q+lo) (q+hi) (q+z) (by omega) (by omega) knots
  linear_combination line

theorem fine_hull_actual_interpolation {rs : Ramps} {rows : GridRows} {cap : Nat} {tab : ScoreRangeTable}
    (ready : cappedScoreRun cap (gridFiberVectors rows)=some tab)
    (passed : tab.all (fineHullRowCheck rs)=true)
    {q z : Int} (actual : pointScore (gridFiberVectors rows) q z) :
    ∃ range : ScoreRange,scoreLookup tab q=some range ∧
      pointScore (gridFiberVectors rows) q range.1 ∧ pointScore (gridFiberVectors rows) q range.2 ∧
      (range.2-range.1)*signedProfile rs (q+z)=
        (range.2-z)*signedProfile rs (q+range.1)+(z-range.1)*signedProfile rs (q+range.2) := by
  obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap _ ready q (point_score_key _ actual)
  have exact := capped_score_run_exact cap _ ready q
  have lookup := capped_score_row_lookup cap _ ready mem
  rw [← key] at exact actual ⊢
  rw [lookup] at exact ⊢
  have check := List.all_eq_true.mp passed row mem
  cases h : row.2 with
  | none =>
    rw [h] at exact
    exact False.elim (exact z actual)
  | some range =>
    rw [h] at exact
    have hb := exact.2.2 z actual
    have ok : profileHullUnbroken rs (row.1+range.1) (row.1+range.2)=true := by
      simpa [fineHullRowCheck,h] using check
    exact ⟨range,rfl,exact.1,exact.2.1,unbroken_fine_hull_interpolation ok hb.1 hb.2⟩

theorem kink_pair_fine_hull_controls :
    fineHullCheck kinkPairRamps 5 [(0,20,0),(1,20,1)]=some true ∧
    fineHullCheck kinkPairRamps 5 [(0,21,-1),(1,21,0)]=some true := by decide

#print axioms unbroken_fine_hull_interpolation
#print axioms fine_hull_actual_interpolation
#print axioms kink_pair_fine_hull_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
