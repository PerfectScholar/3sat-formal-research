import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPointMomentBounds

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def activeThreshold (rs : Ramps) (k : Nat) : Nat :=
  ((rs.filter fun p => decide (p.1≤k)).map Prod.fst).foldr max 0

theorem active_threshold_spec (rs : Ramps) (k : Nat) :
    activeThreshold rs k ∈ 0::rs.map Prod.fst ∧ activeThreshold rs k≤k ∧
      ∀ p ∈ rs, p.1≤k ↔ p.1≤activeThreshold rs k := by
  induction rs with
  | nil => simp [activeThreshold]
  | cons p rs ih =>
    by_cases pass : p.1≤k
    · have eq : activeThreshold (p::rs) k=max p.1 (activeThreshold rs k) := by
        simp [activeThreshold,pass]
      rw [eq]
      refine ⟨?_,max_le pass ih.2.1,?_⟩
      · by_cases order : p.1≤activeThreshold rs k
        · rw [max_eq_right order]
          rcases List.mem_cons.mp ih.1 with z | hm
          · simp [z]
          · simp [hm]
        · rw [max_eq_left (by omega)]
          simp
      · intro e he
        rcases List.mem_cons.mp he with rfl | rest
        · simp [pass]
        · have h := ih.2.2 e rest
          omega
    · have eq : activeThreshold (p::rs) k=activeThreshold rs k := by
        simp [activeThreshold,pass]
      rw [eq]
      refine ⟨?_,ih.2.1,?_⟩
      · rcases List.mem_cons.mp ih.1 with z | hm
        · simp [z]
        · simp [hm]
      · intro e he
        rcases List.mem_cons.mp he with rfl | rest
        · exact ⟨fun h => False.elim (pass h),fun h => h.trans ih.2.1⟩
        · exact ih.2.2 e rest

theorem active_threshold_stats (rs : Ramps) (k : Nat) :
    prefixMass rs (activeThreshold rs k)=prefixMass rs k ∧
      prefixMoment rs (activeThreshold rs k)=prefixMoment rs k := by
  have spec := (active_threshold_spec rs k).2.2
  constructor
  · unfold prefixMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    simp [← spec p hp]
  · unfold prefixMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    simp [← spec p hp]

abbrev ProfilePiece := Int × Int

def signedPieces (rs : Ramps) : List ProfilePiece :=
  (0::rs.map Prod.fst).flatMap fun t =>
    [(-(prefixMass rs t:Int),(prefixMoment rs t:Int)),((prefixMass rs t:Int),(prefixMoment rs t:Int))]

theorem signed_piece_exists (rs : Ramps) (h : Int) :
    ∃ p ∈ signedPieces rs, signedProfile rs h=p.1*h+p.2 := by
  let k := h.natAbs
  let t := activeThreshold rs k
  have mem := (active_threshold_spec rs k).1
  have stats := active_threshold_stats rs k
  have eq := profile_affine rs k
  change signedProfile rs h=(prefixMoment rs k:Int)-(prefixMass rs k:Int)*(k:Int) at eq
  by_cases pos : 0≤h
  · refine ⟨(-(prefixMass rs t:Int),(prefixMoment rs t:Int)),List.mem_flatMap.mpr ⟨t,mem,by simp⟩,?_⟩
    rw [stats.1,stats.2]
    have cast : (k:Int)=h := Int.ofNat_natAbs_of_nonneg pos
    rw [eq,cast]
    ring
  · refine ⟨((prefixMass rs t:Int),(prefixMoment rs t:Int)),List.mem_flatMap.mpr ⟨t,mem,by simp⟩,?_⟩
    rw [stats.1,stats.2]
    have cast : (k:Int)=-h := by unfold k; rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
    rw [eq,cast]
    ring

def headSupportLines (rs : Ramps) (w : Int) : List JointLine :=
  let ps := signedPieces rs
  ps.flatMap fun left => ps.map fun right =>
    (left.1-right.1,(-1:Int),left.1*w+left.2-right.2-signedProfile rs w)

theorem head_difference_line (rs : Ramps) (w h : Int) :
    ∃ l ∈ headSupportLines rs w,
      lineValue l (h,signedProfile rs (w+h)-signedProfile rs h-signedProfile rs w)=0 := by
  obtain ⟨a,ha,ea⟩ := signed_piece_exists rs (w+h)
  obtain ⟨b,hb,eb⟩ := signed_piece_exists rs h
  refine ⟨(a.1-b.1,(-1:Int),a.1*w+a.2-b.2-signedProfile rs w),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  · unfold lineValue
    rw [ea,eb]
    ring

theorem head_difference_cover_necessary (rs : Ramps) (w : Int) (vs : List JointPoint)
    (fit : ∀ p ∈ jointPoints vs,
      p.2=signedProfile rs (w+p.1)-signedProfile rs p.1-signedProfile rs w) :
    lineCoverCheck (headSupportLines rs w) vs=true := by
  apply (line_cover_exact _ _).mpr
  intro p hp
  obtain ⟨l,hl,zero⟩ := head_difference_line rs w p.1
  refine ⟨l,hl,?_⟩
  rw [← fit p hp] at zero
  exact zero

#print axioms signed_piece_exists
#print axioms head_difference_line
#print axioms head_difference_cover_necessary

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

