import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetChainNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def FiberHullAffine (rs : Ramps) (d : Nat×Int) (f : Int→Int) (bs : Charges) : Prop :=
  ∀ q a b, pointScore (customOriginalVectors f bs) q a →
    pointScore (customOriginalVectors f bs) q b → a≤b →
    ∃ l : AffineValue, ∀ h,a≤h→h≤b→patchPairValue rs d.2 h=affineAt l h

theorem custom_head_affine_complete {rs : Ramps} {d : Nat×Int} {f : Int→Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : HeadFits rs d bs)
    (width : (fieldValues ((customOriginalVectors f bs).map Prod.fst)).length≤coarseHeadCap rs bs)
    (affine : FiberHullAffine rs d f bs) :
    customHeadCheck rs d f bs=some true := by
  let cap := coarseHeadCap rs bs
  let vs := customOriginalVectors f bs
  obtain ⟨table,first⟩ := capped_score_run_complete cap vs width
  let samples := fiberSampleRun 2 (table.map Prod.fst) vs
  have cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈table.map Prod.fst := by
    intro q h
    obtain ⟨row,mem,eq⟩ := capped_score_row_for_key cap _ first q h
    rw [← eq]
    exact List.mem_map_of_mem mem
  have exactRow (row : Int×Option ScoreRange) (mem : row∈table) :
      customFiberCheck rs d f cap bs samples row=some true := by
    have rng := capped_score_run_exact cap _ first row.1
    rw [capped_score_row_lookup cap _ first mem] at rng
    have sx := fiber_sample_run_exact 2 (table.map Prod.fst) vs cover row.1
    rcases row with ⟨q,none | range⟩
    · rfl
    · have ordered := (rng.2.2 range.1 rng.1).2
      have interval := head_interval_check_complete ordered (affine q range.1 range.2 rng.1 rng.2.1 ordered)
      let l := headIntervalLine rs d.2 range.1 range.2
      have correctedWidth : (fieldValues ((customCorrectedVectors rs d f 1 l.1 bs).map Prod.fst)).length≤cap := by
        unfold customCorrectedVectors customOriginalVectors at *
        rw [paired_keys]
        rw [paired_keys] at width
        exact width
      obtain ⟨tab,run⟩ := capped_score_run_complete cap _ correctedWidth
      let o := scoreLookup tab q==some (l.2,l.2)
      have decided : customFiberCheck rs d f cap bs samples (q,some range)=some o := by
        simp [customFiberCheck,candidateFiberLine,interval,run,l,o]
      have localFit : CustomFiberFits rs d f bs q := by
        intro s valid _
        have eq := fit s valid
        unfold patchPairValue
        omega
      have good := (custom_fiber_check_exact unique first samples mem sx decided).mpr localFit
      rwa [good] at decided
  have all : (table.map (customFiberCheck rs d f cap bs samples)).all (fun x=>x==some true)=true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hx
    rw [exactRow row mem]
    rfl
  have no : (table.map (customFiberCheck rs d f cap bs samples)).any (fun x=>x==some false)=false := by
    cases h : (table.map (customFiberCheck rs d f cap bs samples)).any (fun x=>x==some false)
    · rfl
    · obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp h
      have a := List.all_eq_true.mp all x hx
      rw [beq_iff_eq] at eq a
      simp_all
  have merged : mergeDecisions (table.map (customFiberCheck rs d f cap bs samples))=some true := by
    simp [mergeDecisions,all,no]
  simpa [customHeadCheck,cap,vs,first,samples] using merged

theorem offset_head_affine_complete {rs : Ramps} {d : Nat×Int} {f : Int→Int} {bs : Charges}
    {r : Ramp} (hr : r∈rs) (mass : 0<r.2) (scale : Nat) (positive : 0<scale) (large : r.1≤ scale)
    (lo : Int) (low : -(scale:Int)<lo) (high : lo≤0)
    (interval : ∀ e∈bs, lo≤e.2-(scale:Int)*f e.2 ∧ e.2-(scale:Int)*f e.2<lo+(scale:Int))
    (unique : (bs.map Prod.fst).Nodup) (tailFit : SampleFits rs bs) (headFit : HeadFits rs d bs)
    (affine : FiberHullAffine rs d f bs) :
    offsetHeadSearch rs d scale bs=some true := by
  have bound : ∀ e∈bs,(e.2-(scale:Int)*f e.2).natAbs≤ scale := by
    intro e he
    have h := interval e he
    omega
  have width : (fieldValues ((customOriginalVectors f bs).map Prod.fst)).length≤coarseHeadCap rs bs := by
    rw [customOriginalVectors,paired_keys]
    exact quotient_coarse_width hr mass scale positive large f bound tailFit unique
  exact offset_head_search_recovers positive low high interval unique
    (custom_head_affine_complete unique headFit width affine)

#print axioms custom_head_affine_complete
#print axioms offset_head_affine_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

