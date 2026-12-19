import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCustomCoarseHead

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem paired_vectors_congr {f g h : Int→Int} {bs : Charges}
    (same : ∀ d∈bs,f d.2=g d.2) : pairedVectors f h bs=pairedVectors g h bs := by
  unfold pairedVectors
  apply List.map_congr_left
  intro d hd
  rw [same d hd]

theorem custom_head_check_congr {rs : Ramps} {d : Nat×Int} {f g : Int→Int} {bs : Charges}
    (same : ∀ e∈bs,f e.2=g e.2) : customHeadCheck rs d f bs=customHeadCheck rs d g bs := by
  have original : customOriginalVectors f bs=customOriginalVectors g bs :=
    paired_vectors_congr same
  have corrected (den num : Int) : customCorrectedVectors rs d f den num bs=
      customCorrectedVectors rs d g den num bs := paired_vectors_congr same
  have fiber (cap : Nat) (samples : FiberSampleTable) (row : Int×Option ScoreRange) :
      customFiberCheck rs d f cap bs samples row=customFiberCheck rs d g cap bs samples row := by
    rcases row with ⟨q,none | range⟩
    · rfl
    · unfold customFiberCheck
      cases e : candidateFiberLine rs d.2 range (fiberSampleLookup samples q) with
      | none => simp [e]
      | some l => simp [e,corrected]
  unfold customHeadCheck
  rw [original]
  apply congrArg (fun k => (cappedScoreRun (coarseHeadCap rs bs) (customOriginalVectors g bs)).bind k)
  funext table
  apply congrArg mergeDecisions
  apply List.map_congr_left
  intro row _
  exact fiber _ _ row

theorem first_head_decision_some {xs : List (Option Bool)} {o : Bool}
    (mem : some o∈xs) : ∃ a,firstHeadDecision xs=some a := by
  by_cases no : xs.any (fun x=>x==some false)=true
  · exact ⟨false,by simp [firstHeadDecision,no]⟩
  · have otrue : o=true := by
      cases o with
      | true => rfl
      | false =>
        exfalso
        apply no
        exact List.any_eq_true.mpr ⟨some false,mem,by decide⟩
    rw [otrue] at mem
    have yes : xs.any (fun x=>x==some true)=true :=
      List.any_eq_true.mpr ⟨some true,mem,by decide⟩
    exact ⟨true,by simp [firstHeadDecision,no,yes]⟩

theorem offset_head_search_complete {rs : Ramps} {d : Nat×Int} {scale k : Nat} {bs : Charges}
    (inside : k<scale) (unique : (bs.map Prod.fst).Nodup) {o : Bool}
    (hit : customHeadCheck rs d (offsetCoeff scale k) bs=some o) :
    offsetHeadSearch rs d scale bs=some o := by
  obtain ⟨j,mem,same⟩ := offset_candidates_complete scale bs k inside
  have eq := custom_head_check_congr (rs:=rs) (d:=d) same
  rw [eq] at hit
  have present : some o∈(offsetCandidates scale bs).map
      (fun j=>customHeadCheck rs d (offsetCoeff scale j) bs) := by
    rw [← hit]
    exact List.mem_map_of_mem mem
  obtain ⟨a,decision⟩ := first_head_decision_some present
  change offsetHeadSearch rs d scale bs=some a at decision
  have sa := offset_head_search_exact unique decision
  have so := custom_head_check_exact unique hit
  have value : a=o := by
    cases a <;> cases o <;> simp_all
  rwa [value] at decision

theorem offset_recovers_coefficients (scale : Nat) (positive : 0<scale) (lo : Int)
    (low : -(scale:Int)<lo) (high : lo≤0) (f : Int→Int) (bs : Charges)
    (interval : ∀ e∈bs, lo≤e.2-(scale:Int)*f e.2 ∧ e.2-(scale:Int)*f e.2<lo+(scale:Int)) :
    ∃ k<scale, ∀ e∈bs, offsetCoeff scale k e.2=f e.2 := by
  let k := (-lo).toNat
  have cast : (k:Int)= -lo := by exact Int.toNat_of_nonneg (by omega)
  have inside : k<scale := by omega
  refine ⟨k,inside,?_⟩
  intro e he
  have h := interval e he
  unfold offsetCoeff
  apply (Int.ediv_eq_iff_of_pos (by omega : 0<(scale:Int))).mpr
  rw [cast]
  constructor <;> nlinarith only [h.1,h.2]

theorem offset_head_search_recovers {rs : Ramps} {d : Nat×Int} {scale : Nat} {lo : Int}
    {f : Int→Int} {bs : Charges} (positive : 0<scale)
    (low : -(scale:Int)<lo) (high : lo≤0)
    (interval : ∀ e∈bs, lo≤e.2-(scale:Int)*f e.2 ∧ e.2-(scale:Int)*f e.2<lo+(scale:Int))
    (unique : (bs.map Prod.fst).Nodup) {o : Bool}
    (hit : customHeadCheck rs d f bs=some o) :
    offsetHeadSearch rs d scale bs=some o := by
  obtain ⟨k,inside,same⟩ := offset_recovers_coefficients scale positive lo low high f bs interval
  have eq := custom_head_check_congr (rs:=rs) (d:=d) same
  exact offset_head_search_complete inside unique (eq.trans hit)

#print axioms offset_head_search_complete
#print axioms offset_recovers_coefficients
#print axioms offset_head_search_recovers

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

