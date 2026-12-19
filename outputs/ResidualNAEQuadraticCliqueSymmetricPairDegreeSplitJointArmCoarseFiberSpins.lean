import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberRange

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def transformedRows (f : Int→Int) (bs : Charges) : Charges :=
  bs.map fun d => (d.1,f d.2)

def pairedVectors (f g : Int→Int) (bs : Charges) : List JointPoint :=
  bs.map fun d => (f d.2,g d.2)

theorem paired_keys (f g : Int→Int) (bs : Charges) :
    (pairedVectors f g bs).map Prod.fst=(transformedRows f bs).map Prod.snd := by
  simp [pairedVectors,transformedRows,List.map_map,Function.comp_def]

theorem actual_paired_point (f g : Int→Int) (bs : Charges) (s : Nat→Int) (valid : Ternary s) :
    pointScore (pairedVectors f g bs) (fieldRows (transformedRows f bs) s) (fieldRows (transformedRows g bs) s) := by
  induction bs with
  | nil => simp [pairedVectors,pointScore,jointPoints,transformedRows,fieldRows]
  | cons d bs ih =>
    apply (point_score_cons (f d.2,g d.2) (pairedVectors f g bs) _ _).mpr
    change pointScore (pairedVectors f g bs) (f d.2*s d.1+fieldRows (transformedRows f bs) s)
      (g d.2*s d.1+fieldRows (transformedRows g bs) s) ∨ _
    rcases valid d.1 with h | h | h
    · apply Or.inr; apply Or.inr
      simpa [transformedRows,fieldRows,h] using ih
    · apply Or.inl
      simpa [h] using ih
    · apply Or.inr; apply Or.inl
      simpa [transformedRows,fieldRows,h] using ih

theorem transformed_field_agrees (f : Int→Int) (bs : Charges) {s t : Nat→Int}
    (same : ∀ d∈bs,t d.1=s d.1) :
    fieldRows (transformedRows f bs) t=fieldRows (transformedRows f bs) s := by
  apply field_agrees
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  exact same e he

theorem paired_point_realized (f g : Int→Int) (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    {q x : Int} (hit : pointScore (pairedVectors f g bs) q x) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (transformedRows f bs) s ∧ x=fieldRows (transformedRows g bs) s := by
  induction bs generalizing q x with
  | nil =>
    have eq : q=0 ∧ x=0 := by simpa [pointScore,pairedVectors,jointPoints,Prod.mk.injEq] using hit
    refine ⟨fun _ => 0,by intro i; exact Or.inr (Or.inl rfl),by simp [eq.1,transformedRows,fieldRows],
      by simp [eq.2,transformedRows,fieldRows]⟩
  | cons d bs ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp unique
    have extend (a b v : Int) (hv : SpinValue v) (ha : pointScore (pairedVectors f g bs) a b) :
        ∃ s : Nat→Int, Ternary s ∧ f d.2*v+a=fieldRows (transformedRows f (d::bs)) s ∧
          g d.2*v+b=fieldRows (transformedRows g (d::bs)) s := by
      obtain ⟨s,valid,left,right⟩ := ih rest ha
      let t := updateSpin s d.1 v
      have sx : t d.1=v := by simp [t,updateSpin]
      have same := zero_head_update away s v
      have l := transformed_field_agrees f bs same
      have r := transformed_field_agrees g bs same
      refine ⟨t,update_ternary valid hv,?_,?_⟩
      · change f d.2*v+a=f d.2*t d.1+fieldRows (transformedRows f bs) t
        rw [left,sx,l]
      · change g d.2*v+b=g d.2*t d.1+fieldRows (transformedRows g bs) t
        rw [right,sx,r]
    rcases (point_score_cons (f d.2,g d.2) (pairedVectors f g bs) q x).mp hit with a | b | c
    · obtain ⟨s,valid,l,r⟩ := extend q x 0 (by simp [SpinValue]) a
      exact ⟨s,valid,by simpa using l,by simpa using r⟩
    · obtain ⟨s,valid,l,r⟩ := extend (q-f d.2) (x-g d.2) 1 (by simp [SpinValue]) b
      exact ⟨s,valid,by simpa using l,by simpa using r⟩
    · obtain ⟨s,valid,l,r⟩ := extend (q+f d.2) (x+g d.2) (-1) (by simp [SpinValue]) c
      exact ⟨s,valid,by simpa using l,by simpa using r⟩

theorem transformed_identity (bs : Charges) : transformedRows (fun x => x) bs=bs := by
  simp [transformedRows]

theorem corrected_derivative_field (rs : Ramps) (d : Nat×Int) (a : Int) (bs : Charges) (s : Nat→Int) :
    fieldRows (transformedRows (fun w => patchPairValue rs d.2 w-a*w) bs) s=
      derivativeField rs d bs s-a*fieldRows bs s := by
  induction bs with
  | nil => simp [transformedRows,derivativeField,derivativeRows,fieldRows]
  | cons e bs ih =>
    change (patchPairValue rs d.2 e.2-a*e.2)*s e.1+fieldRows
      (transformedRows (fun w => patchPairValue rs d.2 w-a*w) bs) s=
      (patchPairValue rs d.2 e.2*s e.1+derivativeField rs d bs s)-
      a*(e.2*s e.1+fieldRows bs s)
    rw [ih]
    ring

theorem score_table_row_lookup (keys : List Int) (f : Int→Option ScoreRange) {row : Int×Option ScoreRange}
    (mem : row∈scoreTable keys f) : scoreLookup (scoreTable keys f) row.1=row.2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  rw [score_lookup_table,ite_eq_left hq]

theorem score_run_row_lookup (keys : List Int) (vs : List JointPoint) {row : Int×Option ScoreRange}
    (mem : row∈scoreRun keys vs) : scoreLookup (scoreRun keys vs) row.1=row.2 := by
  cases vs with
  | nil => exact score_table_row_lookup _ _ mem
  | cons v vs => exact score_table_row_lookup _ _ mem

theorem capped_score_row_lookup (cap : Nat) (vs : List JointPoint) {out : ScoreRangeTable}
    (hit : cappedScoreRun cap vs=some out) {row : Int×Option ScoreRange} (mem : row∈out) :
    scoreLookup out row.1=row.2 := by
  cases h : cappedValues cap (vs.map Prod.fst) with
  | none => simp [cappedScoreRun,h] at hit
  | some keys =>
    have eq : scoreRun keys vs=out := by simpa [cappedScoreRun,h] using hit
    rw [← eq] at mem ⊢
    exact score_run_row_lookup _ _ mem

theorem capped_score_row_for_key (cap : Nat) (vs : List JointPoint) {out : ScoreRangeTable}
    (hit : cappedScoreRun cap vs=some out) (q : Int) (reachable : q∈fieldValues (vs.map Prod.fst)) :
    ∃ row∈out,row.1=q := by
  cases h : cappedValues cap (vs.map Prod.fst) with
  | none => simp [cappedScoreRun,h] at hit
  | some keys =>
    have eq : scoreRun keys vs=out := by simpa [cappedScoreRun,h] using hit
    have k : keys=fieldValues (vs.map Prod.fst) := by
      rw [capped_values_exact] at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    have qMem : q∈keys := by rwa [k]
    rw [← eq]
    cases vs with
    | nil => exact ⟨(q,_),List.mem_map_of_mem qMem,rfl⟩
    | cons v vs => exact ⟨(q,_),List.mem_map_of_mem qMem,rfl⟩

theorem capped_score_same_keys_complete (cap : Nat) (vs us : List JointPoint)
    (keys : vs.map Prod.fst=us.map Prod.fst) {out : ScoreRangeTable}
    (hit : cappedScoreRun cap vs=some out) : ∃ out',cappedScoreRun cap us=some out' := by
  cases h : cappedValues cap (vs.map Prod.fst) with
  | none => simp [cappedScoreRun,h] at hit
  | some xs =>
    rw [keys] at h
    exact ⟨scoreRun xs us,by simp [cappedScoreRun,h]⟩

#print axioms actual_paired_point
#print axioms paired_point_realized
#print axioms corrected_derivative_field
#print axioms capped_score_row_lookup
#print axioms capped_score_same_keys_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

