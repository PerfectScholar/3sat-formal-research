import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def headLowerAnchor (rs : Ramps) (w : Int) : Int :=
  -(((rs.map Prod.fst).sum+w.natAbs+1 : Nat):Int)

def headLineAt (rs : Ramps) (w a : Int) : AffineValue :=
  headIntervalLine rs w a (a+1)

def headAffineLines (rs : Ramps) (w : Int) : List AffineValue :=
  (headLowerAnchor rs w::headKnots rs w).map (headLineAt rs w)

theorem head_lower_anchor_bound (rs : Ramps) (w : Int) (k : Int) (mem : k∈headKnots rs w) :
    headLowerAnchor rs w+1≤k := by
  obtain ⟨r,hr,hk⟩ := List.mem_flatMap.mp mem
  have t : r.1≤(rs.map Prod.fst).sum :=
    List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem hr)
  have abs : -((w.natAbs:Nat):Int)≤w ∧ w≤((w.natAbs:Nat):Int) := by omega
  unfold headLowerAnchor
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp only [Nat.cast_add,Nat.cast_one] <;> omega

theorem head_line_at_right (rs : Ramps) (w a h : Int) (order : a≤h)
    (noKnot : ∀ k∈headKnots rs w,¬(a<k ∧ k<h)) :
    patchPairValue rs w h=affineAt (headLineAt rs w a) h := by
  by_cases eq : h=a
  · rw [eq]
    exact head_interval_line_left rs w a (a+1)
  · have interp := head_difference_between_knots rs w a h (a+1) (by omega) (by omega) noKnot
    unfold headLineAt headIntervalLine affineAt
    rw [ite_eq_right (by omega : a≠a+1)]
    linear_combination -interp

theorem head_line_at_left (rs : Ramps) (w a h : Int) (order : h≤a)
    (noKnot : ∀ k∈headKnots rs w,¬(h<k ∧ k<a+1)) :
    patchPairValue rs w h=affineAt (headLineAt rs w a) h := by
  have interp := head_difference_between_knots rs w h (a+1) a order (by omega) noKnot
  unfold headLineAt headIntervalLine affineAt
  rw [ite_eq_right (by omega : a≠a+1)]
  linear_combination -interp

theorem head_affine_line_exists (rs : Ramps) (w h : Int) :
    ∃ l∈headAffineLines rs w,patchPairValue rs w h=affineAt l h := by
  classical
  let a0 := headLowerAnchor rs w
  let ks := a0::headKnots rs w
  by_cases below : h<a0
  · refine ⟨headLineAt rs w a0,List.mem_map_of_mem List.mem_cons_self,?_⟩
    apply head_line_at_left rs w a0 h (by omega)
    intro k mem _
    have lower := head_lower_anchor_bound rs w k mem
    change a0+1≤k at lower
    omega
  · let active := ks.toFinset.filter (fun k=>k≤h)
    have nonempty : active.Nonempty := ⟨a0,Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr List.mem_cons_self,by omega⟩⟩
    let a := active.max' nonempty
    have chosen := Finset.mem_filter.mp (Finset.max'_mem active nonempty)
    have mem : a∈ks := List.mem_toFinset.mp chosen.1
    refine ⟨headLineAt rs w a,List.mem_map_of_mem mem,?_⟩
    apply head_line_at_right rs w a h chosen.2
    intro k hk inside
    have hm : k∈active := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hk),by omega⟩
    have le := Finset.le_max' active k hm
    change k≤a at le
    omega

theorem head_knots_length (rs : Ramps) (w : Int) : (headKnots rs w).length=4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have step : headKnots (r::rs) w=[-(r.1:Int),(r.1:Int),-(r.1:Int)-w,(r.1:Int)-w]++headKnots rs w := rfl
    rw [step,List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem head_affine_line_count (rs : Ramps) (w : Int) :
    (headAffineLines rs w).length=4*rs.length+1 := by
  simp [headAffineLines,head_knots_length]

theorem head_affine_cover_necessary {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : HeadFits rs d bs) :
    AffineLineCover (headAffineLines rs d.2) (jointHeadVectors rs d bs) := by
  intro p hp
  obtain ⟨s,valid,hfield,hderiv⟩ := joint_head_point_realized rs d bs unique (mem_joint_support.mp hp)
  have e := fit s valid
  rw [← hfield,← hderiv] at e
  obtain ⟨l,mem,eq⟩ := head_affine_line_exists rs d.2 p.1
  refine ⟨l,mem,?_⟩
  unfold patchPairValue at eq
  unfold OnAffineLine
  omega

theorem head_parallel_width_bound {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : HeadFits rs d bs) :
    ∃ l∈headAffineLines rs d.2,
      parallelWidth l.1 (jointHeadVectors rs d bs)≤3*(4*rs.length+1)^3 := by
  obtain ⟨l,mem,bound⟩ := affine_cover_parallel_width (head_affine_cover_necessary unique fit)
  rw [head_affine_line_count] at bound
  exact ⟨l,mem,bound⟩

#print axioms head_affine_line_exists
#print axioms head_affine_line_count
#print axioms head_affine_cover_necessary
#print axioms head_parallel_width_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


