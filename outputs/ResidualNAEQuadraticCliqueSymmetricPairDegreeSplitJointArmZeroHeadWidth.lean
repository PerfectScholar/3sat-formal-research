import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMonotoneHeadFiber

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem joint_support_neg_closed (vs : List JointPoint) {p : JointPoint} (mem : p∈jointSupport vs) :
    jointNeg p∈jointSupport vs := by
  induction vs generalizing p with
  | nil =>
    have eq : p=(0,0) := by simpa using mem
    simp [eq,jointNeg]
  | cons v vs ih =>
    rw [joint_support_cons] at mem ⊢
    simp only [Finset.mem_union,Finset.mem_image] at mem ⊢
    rcases mem with (m | ⟨q,m,rfl⟩) | ⟨q,m,rfl⟩
    · exact Or.inl (Or.inl (ih m))
    · refine Or.inr ⟨jointNeg q,ih m,?_⟩
      apply Prod.ext <;> simp [jointAdd,jointNeg] <;> ring
    · refine Or.inl (Or.inr ⟨jointNeg q,ih m,?_⟩)
      apply Prod.ext <;> simp [jointAdd,jointNeg] <;> ring

theorem head_adjacent_line_exists (rs : Ramps) (w x : Int) :
    ∃ l∈headAffineLines rs w,patchPairValue rs w x=affineAt l x ∧
      patchPairValue rs w (x+1)=affineAt l (x+1) := by
  classical
  let a0 := headLowerAnchor rs w
  let ks := a0::headKnots rs w
  by_cases below : x<a0
  · refine ⟨headLineAt rs w a0,List.mem_map_of_mem List.mem_cons_self,?_,?_⟩
    all_goals
      apply head_line_at_left rs w a0 _ (by omega)
      intro k mem inside
      have bound := head_lower_anchor_bound rs w k mem
      change a0+1≤k at bound
      omega
  · let active := ks.toFinset.filter (fun k=>k≤x)
    have nonempty : active.Nonempty := ⟨a0,Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr List.mem_cons_self,by omega⟩⟩
    let a := active.max' nonempty
    have chosen := Finset.mem_filter.mp (Finset.max'_mem active nonempty)
    have mem : a∈ks := List.mem_toFinset.mp chosen.1
    refine ⟨headLineAt rs w a,List.mem_map_of_mem mem,?_,?_⟩
    all_goals
      apply head_line_at_right rs w a _ (by have := chosen.2; omega)
      intro k hk inside
      have hm : k∈active := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hk),by omega⟩
      have le := Finset.le_max' active k hm
      change k≤a at le
      omega

theorem positive_zero_head_flat_left (rs : Ramps) {w x : Int} (pos : 0<w)
    (mid : signedProfile rs (x-w)+signedProfile rs (x+w)=2*signedProfile rs x) :
    patchPairValue rs w (x-1)=patchPairValue rs w x := by
  have left := midpoint_linear rs x w (-1) (by omega) (by omega) mid
  have upper := midpoint_linear rs x w (w-1) (by omega) (by omega) mid
  rw [show x+(-1)=x-1 by ring] at left
  rw [show x+(w-1)=w+(x-1) by ring] at upper
  apply mul_left_cancel₀ (ne_of_gt pos)
  unfold patchPairValue
  rw [add_comm w x]
  linear_combination upper-left

theorem zero_head_flat_neighbor (rs : Ramps) {w x : Int}
    (zero : signedProfile rs w=0)
    (mid : signedProfile rs (x-w)+signedProfile rs (x+w)=2*signedProfile rs x) :
    ∃ a,patchPairValue rs w a=patchPairValue rs w x ∧
      patchPairValue rs w (a+1)=patchPairValue rs w x := by
  rcases lt_trichotomy w 0 with negative | rfl | positive
  · have reflected : signedProfile rs (-x-(-w))+signedProfile rs (-x+(-w))=2*signedProfile rs (-x) := by
      rw [show -x-(-w)= -(x-w) by ring,show -x+(-w)= -(x+w) by ring,
        signed_profile_even,signed_profile_even,signed_profile_even]
      exact mid
    have eq := positive_zero_head_flat_left rs (w:=-w) (x:=-x) (by omega) reflected
    rw [show -x-1= -(x+1) by ring,patch_pair_neg_both,patch_pair_neg_both] at eq
    exact ⟨x,rfl,eq⟩
  · refine ⟨x,rfl,?_⟩
    simp [patchPairValue,zero]
  · have eq := positive_zero_head_flat_left rs positive mid
    exact ⟨x-1,eq,by simp⟩

theorem zero_profile_graph_point_flat {rs : Ramps} {w : Int} {vs : List JointPoint}
    (zero : signedProfile rs w=0) (fit : HeadGraphFits rs w vs) {p : JointPoint}
    (mem : p∈jointSupport vs) :
    ∃ l∈headAffineLines rs w,l.1=0 ∧ l.2=p.2 := by
  have plus := fit p mem
  have minus := fit (jointNeg p) (joint_support_neg_closed vs mem)
  change patchPairValue rs w (-p.1)= -p.2 at minus
  unfold patchPairValue at plus minus
  rw [show w+(-p.1)= -(p.1-w) by ring,signed_profile_even,signed_profile_even,zero] at minus
  rw [add_comm w p.1,zero] at plus
  have mid : signedProfile rs (p.1-w)+signedProfile rs (p.1+w)=2*signedProfile rs p.1 := by omega
  obtain ⟨a,left,right⟩ := zero_head_flat_neighbor rs zero mid
  obtain ⟨l,inLines,eq1,eq2⟩ := head_adjacent_line_exists rs w a
  have v : affineAt l a=affineAt l (a+1) := by rw [← eq1,← eq2,left,right]
  have small : l.1=0 := by unfold affineAt at v; linarith
  have value : l.2=p.2 := by
    have h := fit p mem
    rw [← left,eq1] at h
    simpa [affineAt,small] using h
  exact ⟨l,inLines,small,value⟩

theorem zero_profile_graph_width {rs : Ramps} {w : Int} {vs : List JointPoint}
    (zero : signedProfile rs w=0) (fit : HeadGraphFits rs w vs) :
    parallelWidth 0 vs≤(headAffineLines rs w).length := by
  rw [parallel_width_card]
  have subset : (jointSupport vs).image (parallelValue 0) ⊆
      ((headAffineLines rs w).map Prod.snd).toFinset := by
    intro y hy
    obtain ⟨p,mem,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,listed,_,value⟩ := zero_profile_graph_point_flat zero fit mem
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨l,listed,by simpa [parallelValue] using value⟩
  exact (Finset.card_le_card subset).trans (by simpa using List.toFinset_card_le ((headAffineLines rs w).map Prod.snd))

def monotoneHeadGraphCheck (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  match cappedScoreRun (headAffineLines rs w).length (parallelVectors 0 vs) with
  | some table=>some (table.all (constantHeadRowCheck rs w))
  | none=>if signedProfile rs w=0 then some false else none

theorem monotone_head_graph_check_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : monotoneHeadGraphCheck rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let cap := (headAffineLines rs w).length
  let pv := parallelVectors 0 vs
  cases run : cappedScoreRun cap pv with
  | some table =>
    have eq : table.all (constantHeadRowCheck rs w)=o := by
      simpa [monotoneHeadGraphCheck,cap,pv,run] using hit
    rw [← eq]
    exact constant_head_table_exact run
  | none =>
    have zero : signedProfile rs w=0 := by
      by_contra bad
      simp [monotoneHeadGraphCheck,cap,pv,run,bad] at hit
    have eq : false=o := by simpa [monotoneHeadGraphCheck,cap,pv,run,zero] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      have bound := zero_profile_graph_width zero fit
      obtain ⟨table,success⟩ := capped_score_run_complete cap pv bound
      rw [run] at success
      contradiction

theorem monotone_head_graph_zero_complete {rs : Ramps} {w : Int} {vs : List JointPoint}
    (zero : signedProfile rs w=0) : ∃ o,monotoneHeadGraphCheck rs w vs=some o := by
  unfold monotoneHeadGraphCheck
  cases cappedScoreRun _ _ <;> simp [zero]

def monotoneHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  monotoneHeadGraphCheck rs d.2 (jointHeadVectors rs d bs)

theorem monotone_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : monotoneHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (monotone_head_graph_check_exact hit).trans (head_graph_fit_exact unique)

theorem monotone_head_zero_complete {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (zero : signedProfile rs d.2=0) :
    ∃ o,monotoneHeadCheck rs d bs=some o :=
  monotone_head_graph_zero_complete zero

#print axioms head_adjacent_line_exists
#print axioms zero_head_flat_neighbor
#print axioms zero_profile_graph_width
#print axioms monotone_head_check_exact
#print axioms monotone_head_zero_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
