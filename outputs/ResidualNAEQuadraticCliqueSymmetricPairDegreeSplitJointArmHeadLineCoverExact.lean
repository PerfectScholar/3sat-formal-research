import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadLineCover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def jointHeadVectors (rs : Ramps) (d : Nat × Int) (bs : Charges) : List JointPoint :=
  bs.map fun e => (e.2,patchPairValue rs d.2 e.2)

theorem joint_head_point_realized (rs : Ramps) (d : Nat × Int) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup) {p : JointPoint} (hp : p ∈ jointPoints (jointHeadVectors rs d bs)) :
    ∃ s : Nat → Int, Ternary s ∧ p.1=fieldRows bs s ∧ p.2=derivativeField rs d bs s := by
  induction bs generalizing p with
  | nil =>
    have eq : p=(0,0) := by simpa [jointHeadVectors,jointPoints] using hp
    refine ⟨fun _ => 0,?_,?_,?_⟩
    · intro i
      exact Or.inr (Or.inl rfl)
    · simp [eq,fieldRows]
    · simp [eq,derivativeField,derivativeRows,fieldRows]
  | cons e bs ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp unique
    have extend (q : JointPoint) (hq : q ∈ jointPoints (jointHeadVectors rs d bs)) (x : Int)
        (validx : SpinValue x) :
        ∃ s : Nat → Int, Ternary s ∧
          e.2*x+q.1=fieldRows (e::bs) s ∧
          patchPairValue rs d.2 e.2*x+q.2=derivativeField rs d (e::bs) s := by
      obtain ⟨s,valid,field,deriv⟩ := ih rest hq
      let t := updateSpin s e.1 x
      have same := zero_head_update away s x
      have f := field_agrees bs same
      have g := derivative_agrees rs d bs same
      have tx : t e.1=x := by simp [t,updateSpin]
      refine ⟨t,update_ternary valid validx,?_,?_⟩
      · change e.2*x+q.1=e.2*t e.1+fieldRows bs t
        rw [field,tx,f]
      · change patchPairValue rs d.2 e.2*x+q.2=patchPairValue rs d.2 e.2*t e.1+derivativeField rs d bs t
        rw [deriv,tx,g]
    change p ∈ (jointPoints (jointHeadVectors rs d bs)++
      (jointPoints (jointHeadVectors rs d bs)).map (jointAdd (e.2,patchPairValue rs d.2 e.2)))++
      (jointPoints (jointHeadVectors rs d bs)).map (jointAdd (jointNeg (e.2,patchPairValue rs d.2 e.2))) at hp
    simp only [List.mem_append,List.mem_map] at hp
    rcases hp with (mem | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · obtain ⟨s,valid,a,b⟩ := extend p mem 0 (by simp [SpinValue])
      exact ⟨s,valid,by simpa using a,by simpa using b⟩
    · obtain ⟨s,valid,a,b⟩ := extend q hq 1 (by simp [SpinValue])
      exact ⟨s,valid,by simpa [jointAdd] using a,by simpa [jointAdd] using b⟩
    · obtain ⟨s,valid,a,b⟩ := extend q hq (-1) (by simp [SpinValue])
      exact ⟨s,valid,by simpa [jointAdd,jointNeg] using a,by simpa [jointAdd,jointNeg] using b⟩

theorem head_fit_line_cover_necessary {rs : Ramps} {d : Nat × Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : HeadFits rs d bs) :
    lineCoverCheck (headSupportLines rs d.2) (jointHeadVectors rs d bs)=true := by
  apply head_difference_cover_necessary
  intro p hp
  obtain ⟨s,valid,hfield,hderiv⟩ := joint_head_point_realized rs d bs unique hp
  have eq := fit s valid
  rw [← hfield,← hderiv] at eq
  omega

theorem sample_fit_line_cover_necessary {rs : Ramps} {d : Nat × Int} {bs : Charges}
    (unique : ((d::bs).map Prod.fst).Nodup) (fit : SampleFits rs (d::bs)) :
    lineCoverCheck (headSupportLines rs d.2) (jointHeadVectors rs d bs)=true := by
  obtain ⟨away,rest⟩ := List.nodup_cons.mp unique
  exact head_fit_line_cover_necessary rest ((sample_head_fit away).mp fit).2

theorem line_extension_false_positive :
    lineCoverCheck (headSupportLines [(0,1)] 1) (jointHeadVectors [(0,1)] (1,1) [(2,1)])=true ∧
      ¬HeadFits [(0,1)] (1,1) [(2,1)] := by
  constructor
  · apply (line_cover_exact _ _).mpr
    intro p hp
    have hvec : jointHeadVectors [(0,1)] (1,1) [(2,1)]=[(1,0)] := by decide
    have hline : ((0,(-1:Int),0):JointLine) ∈ headSupportLines [(0,1)] 1 := by decide
    rw [hvec] at hp
    have cases : p=(0,0) ∨ p=(1,0) ∨ p=(-1,0) := by
      simpa [jointPoints,jointAdd,jointNeg] using hp
    exact ⟨_,hline,by rcases cases with rfl | rfl | rfl <;> rfl⟩
  · intro fit
    have valid : Ternary (fun _ => (-1:Int)) := by intro i; exact Or.inl rfl
    have e := fit (fun _ => -1) valid
    change (0:Int)=-2+0 at e
    omega

#print axioms joint_head_point_realized
#print axioms head_fit_line_cover_necessary
#print axioms sample_fit_line_cover_necessary
#print axioms line_extension_false_positive

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

