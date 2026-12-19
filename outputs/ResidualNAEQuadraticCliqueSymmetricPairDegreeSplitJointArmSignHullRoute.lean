import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def SignHullSimple (h : SignHullSummary) : Prop :=
  h.2=none ∨ ∃ x,h=singletonSignHull x

theorem split_sign_hull_simple {h out : SignHullSummary} (mem : out∈splitSignHull h) :
    SignHullSimple out := by
  cases e : h.2 with
  | none =>
    have eq : out=h := by simpa [splitSignHull,e] using mem
    exact Or.inl (eq ▸ e)
  | some xs =>
    have hm : out∈xs.map singletonSignHull := by simpa [splitSignHull,e] using mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inr ⟨x,rfl⟩

theorem normalize_sign_hull_simple {rs : Ramps} {hs : List SignHullSummary} {h : SignHullSummary}
    (hit : h∈normalizeSignHulls rs hs) : SignHullSimple h := by
  obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp hit
  cases e : groupedSignHull (positiveSignKnots rs) k hs with
  | none => simp [e] at hm
  | some out => exact split_sign_hull_simple (by simpa [e] using hm)

theorem sign_hull_run_simple {rs : Ramps} {ws : List Int} {hs : List SignHullSummary}
    (hit : signHullRun rs ws=some hs) {h : SignHullSummary} (mem : h∈hs) :
    SignHullSimple h := by
  cases ws with
  | nil =>
    have eq : hs=[singletonSignHull 0] := (Option.some.inj hit).symm
    subst hs
    have eq : h=singletonSignHull 0 := by simpa using mem
    exact Or.inr ⟨0,eq⟩
  | cons w ws =>
    cases prev : signHullRun rs ws with
    | none => simp [signHullRun,prev] at hit
    | some old =>
      have step : signHullStep rs w old=some hs := by simpa [signHullRun,prev] using hit
      unfold signHullStep at step
      dsimp only at step
      split at step
      · have eq := Option.some.inj step
        subst hs
        exact normalize_sign_hull_simple mem
      · contradiction

theorem shift_sign_hull_simple {a : SignHullSummary} (h : SignHullSimple a) (v : Int) :
    SignHullSimple (shiftSignHull v a) := by
  rcases h with empty | ⟨x,rfl⟩
  · exact Or.inl (by simp [shiftSignHull,shiftFiberSamples,empty])
  · exact Or.inr ⟨x+v,rfl⟩

def SignHullContained (a b : SignHullSummary) : Prop :=
  b.1.1  ≤  a.1.1 ∧ a.1.2  ≤  b.1.2 ∧
    ∀ xs,b.2=some xs  →  ∃ ys,a.2=some ys ∧ ∀ x∈ys,x∈xs

theorem sign_hull_contained_refl (a : SignHullSummary) : SignHullContained a a :=
  ⟨le_rfl,le_rfl,fun xs h=>⟨xs,h,fun _ h=>h⟩⟩

theorem sign_hull_contained_trans {a b c : SignHullSummary}
    (ab : SignHullContained a b) (bc : SignHullContained b c) : SignHullContained a c := by
  refine ⟨bc.1.trans ab.1,ab.2.1.trans bc.2.1,?_⟩
  intro zs h
  obtain ⟨ys,e,sub⟩ := bc.2.2 zs h
  obtain ⟨xs,f,sub'⟩ := ab.2.2 ys e
  exact ⟨xs,f,fun x xm=>sub x (sub' x xm)⟩

theorem sign_hull_merge_contains (a b : SignHullSummary) :
    SignHullContained a (mergeSignHull a b) ∧ SignHullContained b (mergeSignHull a b) := by
  have sample (xs : List Int) (hit : (mergeSignHull a b).2=some xs) :
      (∃ ys,a.2=some ys ∧ ∀ x∈ys,x∈xs) ∧ (∃ ys,b.2=some ys ∧ ∀ x∈ys,x∈xs) := by
    unfold mergeSignHull at hit
    cases ea : a.2 with
    | none => simp [mergeFiberSamples,ea] at hit
    | some ys =>
      cases eb : b.2 with
      | none => simp [mergeFiberSamples,ea,eb] at hit
      | some zs =>
        change mergeFiberSamples 2 a.2 b.2=some xs at hit
        rw [ea,eb] at hit
        unfold mergeFiberSamples at hit
        simp only [Option.bind_some] at hit
        split at hit
        · have eq := Option.some.inj hit
          subst xs
          exact ⟨⟨ys,rfl,fun x xm=>List.mem_dedup.mpr (List.mem_append.mpr (Or.inl xm))⟩,
            ⟨zs,rfl,fun x xm=>List.mem_dedup.mpr (List.mem_append.mpr (Or.inr xm))⟩⟩
        · contradiction
  exact ⟨⟨min_le_left ..,le_max_left ..,fun xs h=>(sample xs h).1⟩,
    ⟨min_le_right ..,le_max_right ..,fun xs h=>(sample xs h).2⟩⟩

theorem merge_sign_hull_list_contains {hs : List SignHullSummary} {out h : SignHullSummary}
    (hit : mergeSignHullList hs=some out) (mem : h∈hs) : SignHullContained h out := by
  induction hs generalizing out with
  | nil => contradiction
  | cons a hs ih =>
    cases tail : mergeSignHullList hs with
    | none =>
      have empty := merge_sign_hull_list_none tail
      subst hs
      have eq : a=out := by simpa [mergeSignHullList,tail] using hit
      have hm : h=a := by simpa using mem
      rw [← eq,hm]
      exact sign_hull_contained_refl a
    | some b =>
      have eq : mergeSignHull a b=out := by simpa [mergeSignHullList,tail] using hit
      subst out
      rcases List.mem_cons.mp mem with same | mem
      · rw [same]
        exact (sign_hull_merge_contains a b).1
      · exact sign_hull_contained_trans (ih tail mem) (sign_hull_merge_contains a b).2

-- Each shifted state has one destination. A two-point output can only receive
-- singleton source states, because a rich source has more than two actual values.
def normalizedSignHullTarget (rs : Ramps) (hs : List SignHullSummary) (h : SignHullSummary) :
    Option SignHullSummary :=
  let ks := positiveSignKnots rs
  (groupedSignHull ks (signKnotIndex ks h.1.1) hs).map fun merged=>
    if merged.2.isNone then merged else singletonSignHull h.1.1

theorem normalized_sign_hull_target_exact {rs : Ramps} {hs : List SignHullSummary} {h : SignHullSummary}
    (simple : SignHullSimple h) (mem : h∈hs) :
    ∃ out∈normalizeSignHulls rs hs, normalizedSignHullTarget rs hs h=some out ∧
      out.1.1  ≤  h.1.1 ∧ h.1.2  ≤  out.1.2 := by
  let ks := positiveSignKnots rs
  let k := signKnotIndex ks h.1.1
  have hm : h∈hs.filter (signHullInKey ks k) := List.mem_filter.mpr ⟨mem,by simp [signHullInKey,k]⟩
  cases e : groupedSignHull ks k hs with
  | none =>
    have eq := merge_sign_hull_list_none e
    rw [eq] at hm
    contradiction
  | some merged =>
    have sub : SignHullContained h merged := merge_sign_hull_list_contains e hm
    have inNorm (out : SignHullSummary) (m : out∈splitSignHull merged) : out∈normalizeSignHulls rs hs := by
      apply List.mem_flatMap.mpr
      refine ⟨k,List.mem_range.mpr (sign_hull_key_bound rs h),?_⟩
      change out∈(groupedSignHull ks k hs).elim [] splitSignHull
      simpa [e] using m
    cases em : merged.2 with
    | none =>
      refine ⟨merged,inNorm merged (by simp [splitSignHull,em]),?_,sub.1,sub.2.1⟩
      change ((groupedSignHull ks k hs).map _)=_
      simp [e,em]
    | some xs =>
      obtain ⟨ys,hey,subset⟩ := sub.2.2 xs em
      rcases simple with no | ⟨x,rfl⟩
      · rw [no] at hey
        contradiction
      · have eq : ys=[x] := by exact (Option.some.inj hey).symm
        subst ys
        have xm := subset x (by simp)
        have sm : singletonSignHull x∈splitSignHull merged := by
          rw [splitSignHull,em]
          exact List.mem_map_of_mem xm
        refine ⟨singletonSignHull x,inNorm _ sm,?_,le_rfl,le_rfl⟩
        change ((groupedSignHull ks k hs).map _)=_
        simp [e,em,singletonSignHull]

def signHullTarget (rs : Ramps) (w : Int) (hs : List SignHullSummary) (v : Int) (h : SignHullSummary) :
    Option SignHullSummary :=
  normalizedSignHullTarget rs (shiftSignHulls w hs) (shiftSignHull v h)

theorem sign_hull_target_exact {rs : Ramps} {w v : Int} {ws : List Int} {hs out : List SignHullSummary}
    (prior : signHullRun rs ws=some hs) (step : signHullStep rs w hs=some out)
    {h : SignHullSummary} (mem : h∈hs) (move : v=w∨v= -w) :
    ∃ t∈out,signHullTarget rs w hs v h=some t ∧
      t.1.1  ≤  h.1.1+v ∧ h.1.2+v  ≤  t.1.2 := by
  have sm : shiftSignHull v h∈shiftSignHulls w hs := by
    rcases move with rfl | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem mem))
    · exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem mem))
  have ready := shift_sign_hull_simple (sign_hull_run_simple prior mem) v
  obtain ⟨t,tm,hit,low,high⟩ := normalized_sign_hull_target_exact (rs:=rs) ready sm
  unfold signHullStep at step
  dsimp only at step
  split at step
  · have eq := Option.some.inj step
    subst out
    exact ⟨t,tm,hit,low,high⟩
  · contradiction

def signSpinHullKey (rs : Ramps) (bs : Charges) (s : Nat → Int) : Option SignHullSummary :=
  match bs with
  | []=>some (singletonSignHull 0)
  | d::bs=>(signHullRun rs (bs.map Prod.snd)).bind fun old=>
    (signSpinHullKey rs bs s).bind (signHullTarget rs d.2 old (d.2*s d.1))

theorem sign_spin_hull_key_agrees (rs : Ramps) (bs : Charges) {s t : Nat → Int}
    (same : ∀ d∈bs,t d.1=s d.1) : signSpinHullKey rs bs t=signSpinHullKey rs bs s := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    rw [signSpinHullKey,signSpinHullKey,same d List.mem_cons_self,ih (fun e em=>same e (List.mem_cons_of_mem _ em))]

theorem sign_spin_hull_key_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) (s : Nat → Int) (valid : SignSpins s) :
    ∃ h∈hs,signSpinHullKey rs bs s=some h ∧ h.1.1 ≤ fieldRows bs s ∧ fieldRows bs s ≤ h.1.2 := by
  induction bs generalizing hs with
  | nil =>
    have eq : hs=[singletonSignHull 0] := (Option.some.inj hit).symm
    subst hs
    exact ⟨singletonSignHull 0,List.mem_cons_self,rfl,le_rfl,le_rfl⟩
  | cons d bs ih =>
    cases prior : signHullRun rs (bs.map Prod.snd) with
    | none => simp [signHullRun,prior] at hit
    | some old =>
      have step : signHullStep rs d.2 old=some hs := by simpa [signHullRun,prior] using hit
      obtain ⟨h,hm,key,low,high⟩ := ih prior
      have move : d.2*s d.1=d.2∨d.2*s d.1= -d.2 := by
        rcases valid d.1 with eq | eq <;> simp [eq]
      obtain ⟨t,tm,route,l,u⟩ := sign_hull_target_exact prior step hm move
      have eq : fieldRows (d::bs) s=d.2*s d.1+fieldRows bs s := rfl
      refine ⟨t,tm,?_,by omega,by omega⟩
      simp [signSpinHullKey,prior,key,route]

#print axioms normalized_sign_hull_target_exact
#print axioms sign_hull_target_exact
#print axioms sign_spin_hull_key_agrees
#print axioms sign_spin_hull_key_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

