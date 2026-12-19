import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketRound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem matching_rows_projection_perm (ps : List GapPair) :
    (matchingRows ps).Perm (ps.map Prod.fst++ps.map Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.1::p.2::matchingRows ps).Perm (p.1::(ps.map Prod.fst++p.2::ps.map Prod.snd))
    exact (ih.cons p.2).trans List.perm_middle.symm |>.cons p.1

theorem mirror_zip_swap_mem (xs : Charges) {p : GapPair} (mem : p∈xs.zip xs.reverse) :
    p.swap∈xs.zip xs.reverse := by
  have rev : (xs.zip xs.reverse).reverse=xs.reverse.zip xs := by
    unfold List.zip
    rw [List.reverse_zipWith (by simp),List.reverse_reverse]
  have swapped : (xs.zip xs.reverse).map Prod.swap=xs.reverse.zip xs := by
    unfold List.zip
    rw [List.map_zipWith,List.zipWith_comm]
    rfl
  have h := List.mem_map_of_mem (f:=Prod.swap) mem
  rw [swapped,← rev] at h
  exact List.mem_reverse.mp h

theorem mirror_matching_valid (bs : Charges) (unique : (bs.map Prod.fst).Nodup) :
    gapMatchingValid bs (mirrorGapMatching bs)=true := by
  let ordered := bs.insertionSort (fun x y : Nat×Int=>x.2.natAbs≤y.2.natAbs)
  let raw := ordered.zip ordered.reverse
  let selected := mirrorGapMatching bs
  have perm : ordered.Perm bs := List.perm_insertionSort _ _
  have nd : (ordered.map Prod.fst).Nodup := (perm.map Prod.fst).nodup_iff.mpr unique
  have leftMap : raw.map Prod.fst=ordered := List.map_fst_zip (by simp)
  have rightMap : raw.map Prod.snd=ordered.reverse := List.map_snd_zip (by simp)
  have leftRaw : (raw.map fun p=>p.1.1).Nodup := by
    have h : ((raw.map Prod.fst).map Prod.fst).Nodup := by rwa [leftMap]
    simpa only [List.map_map,Function.comp_def] using h
  have rightRaw : (raw.map fun p=>p.2.1).Nodup := by
    have h : ((raw.map Prod.snd).map Prod.fst).Nodup := by
      rw [rightMap,List.map_reverse]
      simpa using nd
    simpa only [List.map_map,Function.comp_def] using h
  have sub : selected.Sublist raw := List.filter_sublist
  have left := (sub.map fun p=>p.1.1).nodup leftRaw
  have right := (sub.map fun p=>p.2.1).nodup rightRaw
  have distinct : ((selected.map (fun p=>p.1.1))++(selected.map (fun p=>p.2.1))).Nodup := by
    rw [List.nodup_append]
    refine ⟨left,right,?_⟩
    intro a ha b hb eq
    obtain ⟨p,pm,pe⟩ := List.mem_map.mp ha
    obtain ⟨q,qm,qe⟩ := List.mem_map.mp hb
    have pm' := List.mem_filter.mp pm
    have qm' := List.mem_filter.mp qm
    have h := mirror_zip_swap_mem ordered qm'.1
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map (fun p : GapPair=>p.1.1) leftRaw)).mp leftRaw
    have same : p=q.swap := inj p pm'.1 q.swap h (by simp only [Prod.swap]; omega)
    have first : p.1.1<p.2.1 := of_decide_eq_true pm'.2
    have second : q.1.1<q.2.1 := of_decide_eq_true qm'.2
    rw [same] at first
    change q.2.1<q.1.1 at first
    omega
  have p := (matching_rows_projection_perm selected).map Prod.fst
  have labelND : ((matchingRows selected).map Prod.fst).Nodup := by
    apply p.nodup_iff.mpr
    simpa only [List.map_append,List.map_map,Function.comp_def] using distinct
  unfold gapMatchingValid
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true_eq.mpr labelND,List.all_eq_true.mpr ?_⟩
  intro d mem
  apply List.contains_iff_mem.mpr
  have both := (matching_rows_projection_perm selected).mem_iff.mp mem
  rcases List.mem_append.mp both with hm | hm
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    apply perm.mem_iff.mp
    rw [← leftMap]
    exact List.mem_map_of_mem (sub.subset hq)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    apply perm.mem_iff.mp
    apply List.mem_reverse.mp
    rw [← rightMap]
    exact List.mem_map_of_mem (sub.subset hq)

theorem matching_rows_filter_sublist (ps : List GapPair) (test : GapPair→Bool) :
    List.Sublist (matchingRows (ps.filter test)) (matchingRows ps) := by
  induction ps with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    by_cases keep : test p=true
    · simp only [List.filter_cons,keep,ite_true]
      exact ih.cons_cons p.2 |>.cons_cons p.1
    · have no : test p=false := Bool.eq_false_iff.mpr keep
      simp only [List.filter_cons,no]
      exact ih.cons p.2 |>.cons p.1

theorem gap_matching_filter_valid {bs : Charges} {ps : List GapPair} (valid : gapMatchingValid bs ps=true)
    (test : GapPair→Bool) : gapMatchingValid bs (ps.filter test)=true := by
  have h := valid
  simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h ⊢
  let sub := matching_rows_filter_sublist ps test
  exact ⟨(sub.map Prod.fst).nodup h.1,fun d mem=>h.2 d (sub.subset mem)⟩

#print axioms mirror_matching_valid
#print axioms gap_matching_filter_valid

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
