import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeChain

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

abbrev FieldScore := Int × Int

def addScore (p q : FieldScore) : FieldScore := (p.1+q.1,p.2+q.2)
def subScore (p q : FieldScore) : FieldScore := (p.1-q.1,p.2-q.2)

def extendScores (w : FieldScore) (xs : List FieldScore) : List FieldScore :=
  (xs++xs.map (fun x => addScore x w)++xs.map (fun x => subScore x w)).dedup

def scoreValues : List FieldScore → List FieldScore
  | [] => [(0,0)]
  | w::ws => extendScores w (scoreValues ws)

def scoreRows (rs : Ramps) (d : Nat × Int) (bs : Charges) : List FieldScore :=
  bs.map fun e => (e.2,patchPairValue rs d.2 e.2)

def actualScore (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) : FieldScore :=
  (fieldRows bs s,derivativeField rs d bs s)

theorem extend_scores_mem (w : FieldScore) (xs : List FieldScore) (z : FieldScore) :
    z ∈ extendScores w xs ↔ ∃ x ∈ xs, z=x ∨ z=addScore x w ∨ z=subScore x w := by
  simp only [extendScores,List.mem_dedup,List.mem_append,List.mem_map]
  constructor
  · rintro ((seen | ⟨x,h,rfl⟩) | ⟨x,h,rfl⟩)
    · exact ⟨z,seen,Or.inl rfl⟩
    · exact ⟨x,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨x,h,Or.inr (Or.inr rfl)⟩
  · rintro ⟨x,h,rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨x,h,rfl⟩)
    · exact Or.inr ⟨x,h,rfl⟩

theorem scores_nodup (ws : List FieldScore) : (scoreValues ws).Nodup := by
  cases ws with
  | nil => simp [scoreValues]
  | cons w ws => exact List.nodup_dedup _

theorem actual_score_mem (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) (valid : Ternary s) :
    actualScore rs d bs s ∈ scoreValues (scoreRows rs d bs) := by
  induction bs with
  | nil => simp [actualScore,scoreRows,scoreValues,fieldRows,derivativeField,derivativeRows]
  | cons e bs ih =>
    apply (extend_scores_mem (e.2,patchPairValue rs d.2 e.2) (scoreValues (scoreRows rs d bs)) _).mpr
    refine ⟨actualScore rs d bs s,ih,?_⟩
    rcases valid e.1 with h | h | h <;>
      simp [actualScore,fieldRows,derivativeField,derivativeRows,addScore,subScore,h] <;> omega

theorem scores_realized (rs : Ramps) (d : Nat × Int) (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    {z : FieldScore} (h : z ∈ scoreValues (scoreRows rs d bs)) :
    ∃ s : Nat → Int, Ternary s ∧ actualScore rs d bs s=z := by
  induction bs generalizing z with
  | nil =>
    have eq : z=(0,0) := by simpa [scoreRows,scoreValues] using h
    exact ⟨fun _ => 0,by simp,by simp [actualScore,fieldRows,derivativeField,derivativeRows,eq]⟩
  | cons e bs ih =>
    have nd := List.nodup_cons.mp unique
    obtain ⟨x,hx,eq⟩ := (extend_scores_mem (e.2,patchPairValue rs d.2 e.2) (scoreValues (scoreRows rs d bs)) z).mp h
    obtain ⟨s,valid,read⟩ := ih nd.2 hx
    have field (v : Int) : fieldRows bs (updateSpin s e.1 v)=x.1 := by
      rw [field_agrees bs (zero_head_update nd.1 s v)]
      exact congrArg Prod.fst read
    have deriv (v : Int) : derivativeField rs d bs (updateSpin s e.1 v)=x.2 := by
      rw [derivative_agrees rs d bs (zero_head_update nd.1 s v)]
      exact congrArg Prod.snd read
    have both (v : Int) : actualScore rs d (e::bs) (updateSpin s e.1 v)=
        (e.2*v+x.1,patchPairValue rs d.2 e.2*v+x.2) := by
      unfold actualScore
      congr 1
      · change e.2*updateSpin s e.1 v e.1+fieldRows bs (updateSpin s e.1 v)=_
        rw [field]
        simp [updateSpin]
      · change patchPairValue rs d.2 e.2*updateSpin s e.1 v e.1+
          derivativeField rs d bs (updateSpin s e.1 v)=_
        rw [deriv]
        simp [updateSpin]
    rcases eq with rfl | rfl | rfl
    · exact ⟨updateSpin s e.1 0,update_ternary valid (by simp [SpinValue]),by rw [both]; simp⟩
    · exact ⟨updateSpin s e.1 1,update_ternary valid (by simp [SpinValue]),by rw [both]; simp [addScore,add_comm]⟩
    · exact ⟨updateSpin s e.1 (-1),update_ternary valid (by simp [SpinValue]),by rw [both]; simp [subScore,sub_eq_add_neg,add_comm]⟩

def scoreCheck (rs : Ramps) (d : Nat × Int) (z : FieldScore) : Bool :=
  signedProfile rs (d.2+z.1) == signedProfile rs z.1+signedProfile rs d.2+z.2

theorem head_fit_scores {rs : Ramps} {d : Nat × Int} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    HeadFits rs d bs ↔ ∀ z ∈ scoreValues (scoreRows rs d bs), scoreCheck rs d z=true := by
  constructor
  · intro fit z hz
    obtain ⟨s,hs,rfl⟩ := scores_realized rs d bs unique hz
    exact beq_iff_eq.mpr (fit s hs)
  · intro check s hs
    exact beq_iff_eq.mp (check _ (actual_score_mem rs d bs s hs))

theorem score_count_bound {rs : Ramps} {d : Nat × Int} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (fit : HeadFits rs d bs) :
    (scoreValues (scoreRows rs d bs)).length ≤ (fieldValues (bs.map Prod.snd)).length := by
  let vs := scoreValues (scoreRows rs d bs)
  let hs := fieldValues (bs.map Prod.snd)
  have mapInto : ∀ z ∈ vs.toFinset, z.1 ∈ hs.toFinset := by
    intro z hz
    obtain ⟨s,valid,rfl⟩ := scores_realized rs d bs unique (List.mem_toFinset.mp hz)
    exact List.mem_toFinset.mpr (actual_field_values bs s valid)
  have injective : Set.InjOn Prod.fst (vs.toFinset : Set FieldScore) := by
    intro a ha b hb same
    have af := (head_fit_scores unique).mp fit a (List.mem_toFinset.mp ha)
    have bf := (head_fit_scores unique).mp fit b (List.mem_toFinset.mp hb)
    simp only [scoreCheck,beq_iff_eq] at af bf
    apply Prod.ext same
    rw [same] at af
    omega
  have count := Finset.card_le_card_of_injOn Prod.fst mapInto injective
  rwa [List.toFinset_card_of_nodup (scores_nodup _),List.toFinset_card_of_nodup (values_nodup _)] at count

#print axioms scores_realized
#print axioms head_fit_scores
#print axioms score_count_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

