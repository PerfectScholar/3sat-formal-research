import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullProduct
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamples
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffine

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def positiveSignKnots (rs : Ramps) : List Int :=
  (rs.filter fun r=>decide (0<r.2)).flatMap fun r=>[-(r.1:Int),(r.1:Int)]

def signKnotIndex (ks : List Int) (x : Int) : Nat :=
  (ks.filter fun k=>decide (k ≤ x)).length

theorem sign_knot_index_mono (ks : List Int) {a b : Int} (le : a ≤ b) :
    signKnotIndex ks a ≤ signKnotIndex ks b := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : k ≤ a
    · have hb : k ≤ b := by omega
      simpa [signKnotIndex,h,hb] using Nat.succ_le_succ ih
    · by_cases hb : k ≤ b
      · simp [signKnotIndex,h,hb] at ih ⊢
        omega
      · simpa [signKnotIndex,h,hb] using ih

theorem sign_knot_index_strict {ks : List Int} {a b k : Int}
    (mem : k∈ks) (lo : a<k) (hi : k ≤ b) :
    signKnotIndex ks a<signKnotIndex ks b := by
  induction ks with
  | nil => contradiction
  | cons d ks ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · have le := sign_knot_index_mono ks (show a ≤ b by omega)
      simp [signKnotIndex,show ¬k ≤ a by omega,hi] at le ⊢
      omega
    · have strict := ih mem
      by_cases h : d ≤ a
      · have hb : d ≤ b := by omega
        simpa [signKnotIndex,h,hb] using Nat.succ_lt_succ strict
      · by_cases hb : d ≤ b
        · simp [signKnotIndex,h,hb] at strict ⊢
          omega
        · simpa [signKnotIndex,h,hb] using strict

theorem positive_knots_mem {rs : Ramps} {r : Ramp} (mem : r∈rs) (mass : 0<r.2) :
    -(r.1:Int)∈positiveSignKnots rs ∧ (r.1:Int)∈positiveSignKnots rs := by
  have h : r∈rs.filter (fun r=>decide (0<r.2)) := List.mem_filter.mpr ⟨mem,decide_eq_true_eq.mpr mass⟩
  exact ⟨List.mem_flatMap.mpr ⟨r,h,by simp⟩,List.mem_flatMap.mpr ⟨r,h,by simp⟩⟩

theorem positive_sign_knots_length (rs : Ramps) : (positiveSignKnots rs).length ≤ 2*rs.length := by
  induction rs with
  | nil => simp [positiveSignKnots]
  | cons r rs ih =>
    by_cases h : 0<r.2 <;> simp [positiveSignKnots,h] at ih ⊢ <;> omega

theorem positive_hull_merge_same_key {rs : Ramps} {a b c d : Int}
    (first : PositiveHullUnbroken rs a b) (second : PositiveHullUnbroken rs c d)
    (same : signKnotIndex (positiveSignKnots rs) a=signKnotIndex (positiveSignKnots rs) c) :
    PositiveHullUnbroken rs (min a c) (max b d) := by
  intro r mem mass
  obtain ⟨an,ap⟩ := first r mem mass
  obtain ⟨cn,cp⟩ := second r mem mass
  obtain ⟨kn,kp⟩ := positive_knots_mem mem mass
  have rule (k : Int) (km : k∈positiveSignKnots rs)
      (h1 : ¬(a<k ∧ k<b)) (h2 : ¬(c<k ∧ k<d)) : ¬(min a c<k ∧ k<max b d) := by
    intro h
    have both : a<k ∧ c<k := by
      by_cases ha : a<k
      · refine ⟨ha,?_⟩
        by_contra hc
        have h' := sign_knot_index_strict km ha (show k ≤ c by omega)
        omega
      · have h' := sign_knot_index_strict km (show c<k by omega) (show k ≤ a by omega)
        omega
    omega
  exact ⟨rule _ kn an cn,rule _ kp ap cp⟩

def positiveHullCheck (rs : Ramps) (lo hi : Int) : Bool :=
  profileHullUnbroken (rs.filter fun r=>decide (0<r.2)) lo hi

theorem positive_hull_check_exact (rs : Ramps) (lo hi : Int) :
    positiveHullCheck rs lo hi=true↔PositiveHullUnbroken rs lo hi := by
  unfold positiveHullCheck profileHullUnbroken PositiveHullUnbroken
  simp only [List.all_eq_true,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h r hr mass=>h r ⟨hr,mass⟩,fun h r hr=>h r hr.1 hr.2⟩

abbrev SignHullSummary := ScoreRange×FiberSamples

def singletonSignHull (x : Int) : SignHullSummary := ((x,x),some [x])

def shiftSignHull (w : Int) (h : SignHullSummary) : SignHullSummary :=
  ((h.1.1+w,h.1.2+w),shiftFiberSamples w h.2)

def mergeSignHull (a b : SignHullSummary) : SignHullSummary :=
  ((min a.1.1 b.1.1,max a.1.2 b.1.2),mergeFiberSamples 2 a.2 b.2)

def splitSignHull (h : SignHullSummary) : List SignHullSummary :=
  match h.2 with
  | none=>[h]
  | some xs=>xs.map singletonSignHull

def SignHullExact (P : Int → Prop) (h : SignHullSummary) : Prop :=
  RangeExact P (some h.1) ∧ SamplesExact 2 P h.2

theorem singleton_sign_hull_exact (x : Int) : SignHullExact (fun y=>y=x) (singletonSignHull x) := by
  simp [SignHullExact,singletonSignHull,RangeExact,SamplesExact]

theorem shift_sign_hull_exact {P : Int → Prop} {h : SignHullSummary} (exactH : SignHullExact P h) (w : Int) :
    SignHullExact (fun x=>P (x-w)) (shiftSignHull w h) :=
  ⟨shift_score_range_exact exactH.1 w,shift_fiber_samples_exact exactH.2 w⟩

theorem merge_sign_hull_exact {P Q : Int → Prop} {a b : SignHullSummary}
    (ea : SignHullExact P a) (eb : SignHullExact Q b) :
    SignHullExact (fun x=>P x∨Q x) (mergeSignHull a b) :=
  ⟨merge_score_range_exact ea.1 eb.1,merge_fiber_samples_exact ea.2 eb.2⟩

theorem sign_hull_overflow_interior {P : Int → Prop} {h : SignHullSummary}
    (exactH : SignHullExact P h) (overflow : h.2=none) :
    ∃ x,P x ∧ h.1.1<x ∧ x<h.1.2 := by
  have sample := exactH.2
  rw [overflow] at sample
  obtain ⟨xs,nd,big,each⟩ := sample
  by_contra no
  push Not at no
  have subset : xs.toFinset⊆({h.1.1,h.1.2}:Finset Int) := by
    intro x hx
    have act := each x (List.mem_toFinset.mp hx)
    have bound := exactH.1.2.2 x act
    have notStrict := no x act
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have card := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup nd] at card
  have two : ({h.1.1,h.1.2}:Finset Int).card ≤ 2 := by
    by_cases h : h.1.1=h.1.2 <;> simp [h]
  omega

theorem split_sign_hull_exact {P : Int → Prop} {h out : SignHullSummary}
    (exactH : SignHullExact P h) (mem : out∈splitSignHull h) :
    ∃ Q : Int → Prop,SignHullExact Q out ∧ (∀ x,Q x → P x) ∧
      (out.1.1=out.1.2 ∨ ∃ x,Q x ∧ out.1.1<x ∧ x<out.1.2) := by
  cases split : h.2 with
  | none =>
    have eq : out=h := by simpa [splitSignHull,split] using mem
    subst out
    exact ⟨P,exactH,fun _ h=>h,Or.inr (sign_hull_overflow_interior exactH split)⟩
  | some xs =>
    have m : out∈xs.map singletonSignHull := by simpa [splitSignHull,split] using mem
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp m
    have es := exactH.2
    rw [split] at es
    refine ⟨fun y=>y=x,singleton_sign_hull_exact x,?_,Or.inl rfl⟩
    intro y eq
    subst y
    exact (es.2.2 x).mp xm

theorem split_sign_hull_covers {P : Int → Prop} {h : SignHullSummary}
    (exactH : SignHullExact P h) {x : Int} (actual : P x) :
    ∃ out∈splitSignHull h,∃ Q : Int → Prop,SignHullExact Q out ∧ Q x ∧ (∀ y,Q y → P y) := by
  cases split : h.2 with
  | none => exact ⟨h,by simp [splitSignHull,split],P,exactH,actual,fun _ h=>h⟩
  | some xs =>
    have es := exactH.2
    rw [split] at es
    have mem := (es.2.2 x).mpr actual
    refine ⟨singletonSignHull x,?_,fun y=>y=x,singleton_sign_hull_exact x,rfl,?_⟩
    · rw [splitSignHull,split]
      exact List.mem_map_of_mem mem
    · intro y eq
      subst y
      exact actual

theorem shift_sign_hull_unbroken_of_fit {rs : Ramps} {bs : Charges} {d : Nat×Int} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (zero : signedProfile rs (r.1:Int)=0)
    (unique : ((d::bs).map Prod.fst).Nodup) (fit : SampleFits rs (d::bs))
    {P : Int → Prop} {h : SignHullSummary} (exactH : SignHullExact P h)
    (support : ∀ x,P x → x∈signValues (bs.map Prod.snd))
    (unbroken : PositiveHullUnbroken rs h.1.1 h.1.2)
    {w : Int} (move : w=d.2∨w= -d.2) :
    PositiveHullUnbroken rs (shiftSignHull w h).1.1 (shiftSignHull w h).1.2 := by
  have tailFit : SampleFits rs bs := sample_fit_append_right (as:=[d]) unique fit
  have nd := (List.nodup_cons.mp unique).2
  have lo := support _ exactH.1.1
  have hi := support _ exactH.1.2.1
  have ordered := (exactH.1.2.2 _ exactH.1.1).2
  have close := sign_unbroken_close hr mass nd tailFit lo hi ordered unbroken
  have moved (x : Int) (mem : x∈signValues (bs.map Prod.snd)) :
      x+w∈signValues ((d::bs).map Prod.snd) := by
    apply (sign_values_mem d.2 _ _).mpr
    refine ⟨x,mem,?_⟩
    rcases move with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  apply sign_near_unbroken zero unique fit (moved _ lo) (moved _ hi) (by omega)
  simpa [shiftSignHull] using close

#print axioms sign_knot_index_strict
#print axioms positive_hull_merge_same_key
#print axioms split_sign_hull_exact
#print axioms split_sign_hull_covers
#print axioms shift_sign_hull_unbroken_of_fit

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

