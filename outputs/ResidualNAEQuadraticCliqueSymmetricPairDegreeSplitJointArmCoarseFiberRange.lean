import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmRoundedCoarse

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev ScoreRange := Int×Int
abbrev ScoreRangeTable := List (Int×Option ScoreRange)

def RangeExact (P : Int→Prop) : Option ScoreRange → Prop
  | none => ∀ x, ¬P x
  | some bounds => P bounds.1 ∧ P bounds.2 ∧ ∀ x, P x → bounds.1≤x ∧ x≤bounds.2

def mergeScoreRange (a b : Option ScoreRange) : Option ScoreRange :=
  match a,b with
  | none,y => y
  | x,none => x
  | some x,some y => some (min x.1 y.1,max x.2 y.2)

def shiftScoreRange (w : Int) (a : Option ScoreRange) : Option ScoreRange :=
  a.map fun p => (p.1+w,p.2+w)

theorem range_exact_congr {P Q : Int→Prop} {a : Option ScoreRange}
    (equiv : ∀ x,P x↔Q x) (h : RangeExact P a) : RangeExact Q a := by
  cases a with
  | none => exact fun x q => h x ((equiv x).mpr q)
  | some z => exact ⟨(equiv _).mp h.1,(equiv _).mp h.2.1,fun x q => h.2.2 x ((equiv x).mpr q)⟩

theorem merge_score_range_exact {P Q : Int→Prop} {a b : Option ScoreRange}
    (ha : RangeExact P a) (hb : RangeExact Q b) :
    RangeExact (fun x => P x ∨ Q x) (mergeScoreRange a b) := by
  cases a with
  | none =>
    apply range_exact_congr (P:=Q) (Q:=fun x=>P x ∨ Q x) _ hb
    intro x
    exact ⟨Or.inr,fun h => h.resolve_left (ha x)⟩
  | some a =>
    cases b with
    | none =>
      apply range_exact_congr (P:=P) (Q:=fun x=>P x ∨ Q x) _ ha
      intro x
      exact ⟨Or.inl,fun h => h.resolve_right (hb x)⟩
    | some b =>
      change (P (min a.1 b.1) ∨ Q (min a.1 b.1)) ∧
        (P (max a.2 b.2) ∨ Q (max a.2 b.2)) ∧
        ∀ x, P x ∨ Q x → min a.1 b.1≤x ∧ x≤max a.2 b.2
      refine ⟨?_,?_,?_⟩
      · by_cases h : a.1≤b.1
        · rw [min_eq_left h]
          exact Or.inl ha.1
        · rw [min_eq_right (by omega)]
          exact Or.inr hb.1
      · by_cases h : a.2≤b.2
        · rw [max_eq_right h]
          exact Or.inr hb.2.1
        · rw [max_eq_left (by omega)]
          exact Or.inl ha.2.1
      · intro x h
        rcases h with p | q
        · exact ⟨(min_le_left _ _).trans (ha.2.2 x p).1,(ha.2.2 x p).2.trans (le_max_left _ _)⟩
        · exact ⟨(min_le_right _ _).trans (hb.2.2 x q).1,(hb.2.2 x q).2.trans (le_max_right _ _)⟩

theorem shift_score_range_exact {P : Int→Prop} {a : Option ScoreRange} (ha : RangeExact P a) (w : Int) :
    RangeExact (fun x => P (x-w)) (shiftScoreRange w a) := by
  cases a with
  | none => exact fun x => ha (x-w)
  | some p =>
    change P (p.1+w-w) ∧ P (p.2+w-w) ∧
      ∀ x,P (x-w)→p.1+w≤x ∧ x≤p.2+w
    refine ⟨by simpa using ha.1,by simpa using ha.2.1,?_⟩
    intro x h
    have b := ha.2.2 (x-w) h
    omega

def pointScore (vs : List JointPoint) (q x : Int) : Prop := (q,x)∈jointPoints vs

theorem point_score_cons (v : JointPoint) (vs : List JointPoint) (q x : Int) :
    pointScore (v::vs) q x ↔ pointScore vs q x ∨
      pointScore vs (q-v.1) (x-v.2) ∨ pointScore vs (q+v.1) (x+v.2) := by
  unfold pointScore
  change (q,x)∈(jointPoints vs++(jointPoints vs).map (jointAdd v))++
    (jointPoints vs).map (jointAdd (jointNeg v)) ↔ _
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro ((h | ⟨p,hp,eq⟩) | ⟨p,hp,eq⟩)
    · exact Or.inl h
    · have same : p=(q-v.1,x-v.2) := by
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        simp only [jointAdd] at a b
        apply Prod.ext <;> omega
      exact Or.inr (Or.inl (same ▸ hp))
    · have same : p=(q+v.1,x+v.2) := by
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        simp only [jointAdd,jointNeg] at a b
        apply Prod.ext <;> omega
      exact Or.inr (Or.inr (same ▸ hp))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨(q-v.1,x-v.2),h,?_⟩)
      apply Prod.ext <;> simp [jointAdd]
    · refine Or.inr ⟨(q+v.1,x+v.2),h,?_⟩
      apply Prod.ext <;> simp [jointAdd,jointNeg]

theorem point_score_key (vs : List JointPoint) {q x : Int} (h : pointScore vs q x) :
    q∈fieldValues (vs.map Prod.fst) := by
  induction vs generalizing q x with
  | nil => have eq : q=0 ∧ x=0 := by simpa [pointScore,jointPoints,Prod.mk.injEq] using h
           simp [fieldValues,eq.1]
  | cons v vs ih =>
    apply (extend_values_mem v.1 _ q).mpr
    rcases (point_score_cons v vs q x).mp h with a | b | c
    · exact ⟨q,ih a,Or.inl rfl⟩
    · exact ⟨q-v.1,ih b,Or.inr (Or.inl (by omega))⟩
    · exact ⟨q+v.1,ih c,Or.inr (Or.inr (by omega))⟩

def scoreTable (keys : List Int) (f : Int→Option ScoreRange) : ScoreRangeTable :=
  keys.map fun q => (q,f q)

def scoreLookup (table : ScoreRangeTable) (q : Int) : Option ScoreRange :=
  (table.find? fun p => p.1==q).bind Prod.snd

theorem score_lookup_table (keys : List Int) (f : Int→Option ScoreRange) (q : Int) :
    scoreLookup (scoreTable keys f) q=if q∈keys then f q else none := by
  induction keys with
  | nil => simp [scoreLookup,scoreTable]
  | cons k keys ih =>
    by_cases eq : k=q
    · subst k
      simp [scoreTable,scoreLookup]
    · have neq : (k==q)=false := by simp [eq]
      simp only [scoreTable,List.map_cons,scoreLookup,List.find?_cons,neq,
        List.mem_cons,Ne.symm eq,false_or] at ih ⊢
      exact ih

def scoreStart (keys : List Int) : ScoreRangeTable :=
  scoreTable keys fun q => if q=0 then some (0,0) else none

def scoreUpdate (keys : List Int) (v : JointPoint) (table : ScoreRangeTable) : ScoreRangeTable :=
  scoreTable keys fun q => mergeScoreRange (scoreLookup table q)
    (mergeScoreRange (shiftScoreRange v.2 (scoreLookup table (q-v.1)))
      (shiftScoreRange (-v.2) (scoreLookup table (q+v.1))))

def scoreRun (keys : List Int) : List JointPoint → ScoreRangeTable
  | [] => scoreStart keys
  | v::vs => scoreUpdate keys v (scoreRun keys vs)

theorem score_run_exact (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (q : Int) :
    RangeExact (pointScore vs q) (scoreLookup (scoreRun keys vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [scoreRun,scoreStart,score_lookup_table]
    by_cases zero : q=0
    · subst q
      have mem := cover 0 (by simp [fieldValues])
      simp [mem,RangeExact,pointScore,jointPoints]
    · by_cases mem : q∈keys <;> simp [zero,mem,RangeExact,pointScore,jointPoints]
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [scoreRun,scoreUpdate,score_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      have a := ih sub q
      have b := shift_score_range_exact (ih sub (q-v.1)) v.2
      have c := shift_score_range_exact (ih sub (q+v.1)) (-v.2)
      apply range_exact_congr _ (merge_score_range_exact a (merge_score_range_exact b c))
      intro x
      rw [point_score_cons]
      simp [sub_neg_eq_add]
    · rw [ite_eq_right mem]
      exact fun x h => mem (cover q (point_score_key _ h))

theorem score_run_length (keys : List Int) (vs : List JointPoint) :
    (scoreRun keys vs).length=keys.length := by
  cases vs <;> simp [scoreRun,scoreStart,scoreUpdate,scoreTable]

def cappedScoreRun (cap : Nat) (vs : List JointPoint) : Option ScoreRangeTable :=
  (cappedValues cap (vs.map Prod.fst)).map fun keys => scoreRun keys vs

theorem capped_score_run_exact (cap : Nat) (vs : List JointPoint) {out : ScoreRangeTable}
    (hit : cappedScoreRun cap vs=some out) (q : Int) :
    RangeExact (pointScore vs q) (scoreLookup out q) := by
  cases e : cappedValues cap (vs.map Prod.fst) with
  | none => simp [cappedScoreRun,e] at hit
  | some keys =>
    have eq : scoreRun keys vs=out := by simpa [cappedScoreRun,e] using hit
    rw [← eq]
    apply score_run_exact
    have v : keys=fieldValues (vs.map Prod.fst) := by
      rw [capped_values_exact] at e
      split at e
      · exact (Option.some.inj e).symm
      · contradiction
    rw [v]
    exact fun _ h => h

theorem capped_score_run_complete (cap : Nat) (vs : List JointPoint)
    (width : (fieldValues (vs.map Prod.fst)).length≤cap) :
    ∃ out,cappedScoreRun cap vs=some out := by
  rw [cappedScoreRun,capped_values_exact,ite_eq_left width]
  exact ⟨_,rfl⟩

#print axioms score_run_exact
#print axioms score_run_length
#print axioms capped_score_run_exact
#print axioms capped_score_run_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

