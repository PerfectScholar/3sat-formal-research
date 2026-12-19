import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeScores

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

theorem score_extend_length (w : FieldScore) {xs : List FieldScore} (unique : xs.Nodup) :
    xs.length ≤ (extendScores w xs).length := by
  have sub : xs.toFinset ⊆ (extendScores w xs).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr ((extend_scores_mem w xs x).mpr ⟨x,List.mem_toFinset.mp hx,Or.inl rfl⟩)
  have le := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup (List.nodup_dedup _)] at le

theorem score_expand_bound (w : FieldScore) (xs : List FieldScore) :
    (extendScores w xs).length ≤ 3*xs.length := by
  unfold extendScores
  have h := (List.dedup_sublist (xs++xs.map (fun x => addScore x w)++xs.map (fun x => subScore x w))).length_le
  simp only [List.length_append,List.length_map] at h
  omega

def cappedScores (cap : Nat) : List FieldScore → Option (List FieldScore)
  | [] => if 1 ≤ cap then some [(0,0)] else none
  | w::ws => (cappedScores cap ws).bind fun xs =>
      let ys := extendScores w xs
      if ys.length ≤ cap then some ys else none

theorem capped_scores_exact (cap : Nat) (ws : List FieldScore) :
    cappedScores cap ws=if (scoreValues ws).length ≤ cap then some (scoreValues ws) else none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [cappedScores,ih]
    by_cases h : (scoreValues ws).length ≤ cap
    · rw [ite_eq_left h]
      rfl
    · have len := score_extend_length w (scores_nodup ws)
      have too : ¬ (extendScores w (scoreValues ws)).length ≤ cap := by omega
      simp [h,scoreValues,too]

def headCheck (rs : Ramps) (cap : Nat) (d : Nat × Int) (bs : Charges) : Bool :=
  (cappedScores cap (scoreRows rs d bs)).elim false (fun xs => xs.all (scoreCheck rs d))

def chainCheck (rs : Ramps) (cap : Nat) : Charges → Bool
  | [] => true
  | d::bs => headCheck rs cap d bs && chainCheck rs cap bs

theorem head_check_sound {rs : Ramps} {cap : Nat} {d : Nat × Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : headCheck rs cap d bs=true) :
    HeadFits rs d bs := by
  rw [head_fit_scores unique]
  unfold headCheck at passed
  rw [capped_scores_exact] at passed
  split at passed
  · simpa [List.all_eq_true] using passed
  · simp at passed

theorem head_check_complete {rs : Ramps} {cap : Nat} {d : Nat × Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap)
    (fit : HeadFits rs d bs) : headCheck rs cap d bs=true := by
  have limit := (score_count_bound unique fit).trans bound
  rw [headCheck,capped_scores_exact,ite_eq_left limit]
  simpa [List.all_eq_true] using (head_fit_scores unique).mp fit

theorem chain_check_sound {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : chainCheck rs cap bs=true) :
    SampleFits rs bs := by
  apply (chain_fit_exact rs bs unique).mp
  induction bs with
  | nil => trivial
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    simp only [chainCheck,Bool.and_eq_true] at passed
    exact ⟨head_check_sound nd passed.1,ih nd passed.2⟩

theorem chain_check_complete {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap)
    (fit : SampleFits rs bs) : chainCheck rs cap bs=true := by
  have chain := (chain_fit_exact rs bs unique).mpr fit
  clear fit
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    have tail : (fieldValues (bs.map Prod.snd)).length ≤ cap :=
      (extend_length d.2 (values_nodup _)).trans bound
    simp only [chainCheck,Bool.and_eq_true]
    exact ⟨head_check_complete nd tail chain.1,ih nd tail chain.2⟩

theorem bounded_general_quadratic {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (bound : (fieldValues (bs.map Prod.snd)).length ≤ cap) :
    chainCheck rs cap bs=true ↔ SampleFits rs bs :=
  ⟨chain_check_sound unique,chain_check_complete unique bound⟩

#print axioms score_expand_bound
#print axioms capped_scores_exact
#print axioms chain_check_sound
#print axioms bounded_general_quadratic

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

