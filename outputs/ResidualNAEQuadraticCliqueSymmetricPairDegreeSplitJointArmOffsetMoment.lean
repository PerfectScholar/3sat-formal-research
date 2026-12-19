import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetCoarse

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem scaled_field_values_mem (a : Int) (xs : List Int) (y : Int) :
    y∈fieldValues (xs.map (fun x=>a*x))↔∃ x∈fieldValues xs,y=a*x := by
  induction xs generalizing y with
  | nil => simp [fieldValues]
  | cons w xs ih =>
    simp only [List.map_cons,fieldValues,extend_values_mem]
    constructor
    · rintro ⟨z,zm,eq⟩
      obtain ⟨x,xm,h⟩ := (ih z).mp zm
      rcases eq with eq | eq | eq
      · exact ⟨x,⟨x,xm,Or.inl rfl⟩,eq.trans h⟩
      · exact ⟨x+w,⟨x,xm,Or.inr (Or.inl rfl)⟩,by rw [eq,h]; ring⟩
      · exact ⟨x-w,⟨x,xm,Or.inr (Or.inr rfl)⟩,by rw [eq,h]; ring⟩
    · rintro ⟨x,xm,eq⟩
      obtain ⟨z,zm,h⟩ := xm
      refine ⟨a*z,(ih _).mpr ⟨z,zm,rfl⟩,?_⟩
      rcases h with rfl | rfl | rfl
      · exact Or.inl eq
      · exact Or.inr (Or.inl (by rw [eq]; ring))
      · exact Or.inr (Or.inr (by rw [eq]; ring))

theorem scaled_field_values_width (a : Int) (xs : List Int) :
    (fieldValues (xs.map (fun x=>a*x))).length≤(fieldValues xs).length := by
  have eq : (fieldValues (xs.map (fun x=>a*x))).toFinset=
      (fieldValues xs).toFinset.image (fun x=>a*x) := by
    ext y
    simp only [List.mem_toFinset,Finset.mem_image,scaled_field_values_mem]
    exact ⟨fun ⟨x,m,h⟩=>⟨x,m,h.symm⟩,fun ⟨x,m,h⟩=>⟨x,m,h.symm⟩⟩
  have count := Finset.card_image_le (s:=(fieldValues xs).toFinset) (f:=fun x=>a*x)
  rwa [← eq,List.toFinset_card_of_nodup (values_nodup _),List.toFinset_card_of_nodup (values_nodup _)] at count

def offsetMomentRows (scale offset : Nat) (bs : Charges) : GridRows :=
  bs.map fun d=>
    let base := (scale:Int)*offsetCoeff scale offset d.2
    (d.1,base,d.2-base)

theorem offset_moment_actual (scale offset : Nat) (bs : Charges) :
    perturbedRows (offsetMomentRows scale offset bs)=bs := by
  simp [perturbedRows,offsetMomentRows,List.map_map,Function.comp_def,perturbRow]

theorem offset_moment_labels (scale offset : Nat) (bs : Charges) :
    (offsetMomentRows scale offset bs).map Prod.fst=bs.map Prod.fst := by
  simp [offsetMomentRows,List.map_map,Function.comp_def]

theorem offset_moment_carrier_bound {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (scale offset : Nat) (scalePos : 0<scale)
    (large : r.1 ≤ scale) (inside : offset<scale) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    (fieldValues ((gridFiberVectors (offsetMomentRows scale offset bs)).map Prod.fst)).length≤coarseHeadCap rs bs := by
  have eq : (gridFiberVectors (offsetMomentRows scale offset bs)).map Prod.fst=
      ((transformedRows (offsetCoeff scale offset) bs).map Prod.snd).map (fun x=>(scale:Int)*x) := by
    simp [gridFiberVectors,offsetMomentRows,transformedRows,List.map_map,Function.comp_def]
  rw [eq]
  exact (scaled_field_values_width _ _).trans
    (offset_coarse_width hr positive scale offset scalePos large inside fit unique)

def offsetMomentCandidate (rs : Ramps) (bs : Charges) (r : Ramp) (offset : Nat) : Option Bool :=
  let scale := max 1 r.1
  let rows := offsetMomentRows scale offset bs
  if 0<r.2 ∧ offset<scale then
    match cappedScoreRun (coarseHeadCap rs bs) (gridFiberVectors rows) with
    | none=>some false
    | some table=>mergeDecisions (table.map (fineMomentRowCheck rs (table.map Prod.fst) rows))
  else none

theorem offset_moment_candidate_exact {rs : Ramps} {bs : Charges} {r : Ramp} {offset : Nat} {o : Bool}
    (hr : r∈rs) (unique : (bs.map Prod.fst).Nodup) (hit : offsetMomentCandidate rs bs r offset=some o) :
    o=true↔SampleFits rs bs := by
  let scale := max 1 r.1
  let rows := offsetMomentRows scale offset bs
  let cap := coarseHeadCap rs bs
  by_cases pass : 0<r.2 ∧ offset<scale
  · cases ready : cappedScoreRun cap (gridFiberVectors rows) with
    | none =>
      have eq : false=o := by simpa [offsetMomentCandidate,scale,rows,cap,pass,ready] using hit
      rw [← eq]
      constructor
      · intro h
        contradiction
      · intro fit
        have bound := offset_moment_carrier_bound hr pass.1 scale offset (by unfold scale; omega)
          (by unfold scale; omega) pass.2 fit unique
        obtain ⟨table,ok⟩ := capped_score_run_complete cap (gridFiberVectors rows) bound
        rw [ready] at ok
        contradiction
    | some table =>
      have result : fineMomentCheck rs cap rows=some o := by
        unfold fineMomentCheck
        rw [ready]
        simpa [offsetMomentCandidate,scale,rows,cap,pass,ready] using hit
      have nd : (rows.map Prod.fst).Nodup := by rw [offset_moment_labels]; exact unique
      have exact := fine_moment_check_exact nd result
      rwa [offset_moment_actual] at exact
  · change (if 0<r.2 ∧ offset<scale then _ else none)=some o at hit
    rw [ite_eq_right pass] at hit
    contradiction

def offsetMomentResults (rs : Ramps) (bs : Charges) : List (Option Bool) :=
  rs.flatMap fun r=>(offsetCandidates (max 1 r.1) bs).map fun offset=>
    offsetMomentCandidate rs bs r offset

def offsetMomentSample (rs : Ramps) (bs : Charges) : Option Bool :=
  match firstHeadDecision (offsetMomentResults rs bs) with
  | some o=>some o
  | none=>bucketMomentSample rs bs

theorem offset_moment_result_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈offsetMomentResults rs bs) :
    o=true↔SampleFits rs bs := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨offset,_,eq⟩ := List.mem_map.mp h
  exact offset_moment_candidate_exact hr unique eq

theorem offset_moment_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : offsetMomentSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  cases h : firstHeadDecision (offsetMomentResults rs bs) with
  | none =>
    exact bucket_moment_sample_exact unique (by simpa [offsetMomentSample,h] using hit)
  | some b =>
    have eq : b=o := by simpa [offsetMomentSample,h] using hit
    rw [← eq]
    exact offset_moment_result_exact unique (first_head_decision_mem h)

#print axioms scaled_field_values_width
#print axioms offset_moment_carrier_bound
#print axioms offset_moment_candidate_exact
#print axioms offset_moment_sample_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
