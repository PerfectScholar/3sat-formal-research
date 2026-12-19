import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullNormalize

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def shiftSignHulls (w : Int) (hs : List SignHullSummary) : List SignHullSummary :=
  hs.map (shiftSignHull w)++hs.map (shiftSignHull (-w))

def signHullStep (rs : Ramps) (w : Int) (hs : List SignHullSummary) : Option (List SignHullSummary) :=
  let next := shiftSignHulls w hs
  if next.all (fun h=>positiveHullCheck rs h.1.1 h.1.2) then some (normalizeSignHulls rs next) else none

def signHullRun (rs : Ramps) : List Int → Option (List SignHullSummary)
  | []=>some [singletonSignHull 0]
  | w::ws=>(signHullRun rs ws).bind (signHullStep rs w)

theorem shifted_sign_hull_family {w : Int} {ws : List Int} {hs : List SignHullSummary}
    (family : SignHullFamily (fun x=>x∈signValues ws) hs) :
    SignHullFamily (fun x=>x∈signValues (w::ws)) (shiftSignHulls w hs) := by
  have shiftIn (v : Int) (move : v=w∨v= -w) {h : SignHullSummary}
      (inside : SignHullIn (fun x=>x∈signValues ws) h) :
      SignHullIn (fun x=>x∈signValues (w::ws)) (shiftSignHull v h) := by
    obtain ⟨P,exactH,sub⟩ := inside
    refine ⟨fun x=>P (x-v),shift_sign_hull_exact exactH v,?_⟩
    intro x actual
    apply (sign_values_mem w ws x).mpr
    refine ⟨x-v,sub _ actual,?_⟩
    rcases move with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  constructor
  · intro h mem
    rcases List.mem_append.mp mem with pos | neg
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp pos
      exact shiftIn w (Or.inl rfl) (family.1 a am)
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp neg
      exact shiftIn (-w) (Or.inr rfl) (family.1 a am)
  · intro x actual
    obtain ⟨y,ym,move⟩ := (sign_values_mem w ws x).mp actual
    obtain ⟨h,hm,P,exactH,py,sub⟩ := family.2 y ym
    have shifted (v : Int) (choice : v=w∨v= -w) :
        SignHullHit (fun z=>z∈signValues (w::ws)) (shiftSignHull v h) (y+v) := by
      refine ⟨fun z=>P (z-v),shift_sign_hull_exact exactH v,by simpa using py,?_⟩
      intro z act
      apply (sign_values_mem w ws z).mpr
      refine ⟨z-v,sub _ act,?_⟩
      rcases choice with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases move with rfl | rfl
    · exact ⟨shiftSignHull w h,List.mem_append.mpr (Or.inl (List.mem_map_of_mem hm)),shifted w (Or.inl rfl)⟩
    · refine ⟨shiftSignHull (-w) h,List.mem_append.mpr (Or.inr (List.mem_map_of_mem hm)),?_⟩
      simpa [sub_eq_add_neg] using shifted (-w) (Or.inr rfl)

theorem sign_hull_step_sound {rs : Ramps} {w : Int} {ws : List Int} {hs out : List SignHullSummary}
    (family : SignHullFamily (fun x=>x∈signValues ws) hs) (hit : signHullStep rs w hs=some out) :
    SignHullFamily (fun x=>x∈signValues (w::ws)) out ∧
      (∀ h∈out,PositiveHullUnbroken rs h.1.1 h.1.2 ∧
        (h.1.1=h.1.2∨∃ x∈signValues (w::ws),h.1.1<x ∧ x<h.1.2)) ∧
      out.length ≤ 2*((positiveSignKnots rs).length+1) := by
  let next := shiftSignHulls w hs
  by_cases ready : next.all (fun h=>positiveHullCheck rs h.1.1 h.1.2)=true
  · have eq : normalizeSignHulls rs next=out := by simpa [signHullStep,next,ready] using hit
    subst out
    have f := shifted_sign_hull_family (w:=w) family
    have pass : ∀ h∈next,PositiveHullUnbroken rs h.1.1 h.1.2 := fun h hm=>
      (positive_hull_check_exact _ _ _).mp (List.all_eq_true.mp ready h hm)
    obtain ⟨fam,good⟩ := normalize_sign_hulls_sound f pass
    exact ⟨fam,good,sign_hull_normalize_width (rs:=rs) f⟩
  · simp [signHullStep,next,ready] at hit

theorem sign_hull_run_sound {rs : Ramps} {ws : List Int} {out : List SignHullSummary}
    (hit : signHullRun rs ws=some out) :
    SignHullFamily (fun x=>x∈signValues ws) out ∧
      (∀ h∈out,PositiveHullUnbroken rs h.1.1 h.1.2 ∧
        (h.1.1=h.1.2∨∃ x∈signValues ws,h.1.1<x ∧ x<h.1.2)) ∧
      out.length ≤ 2*((positiveSignKnots rs).length+1) := by
  induction ws generalizing out with
  | nil =>
    have eq : out=[singletonSignHull 0] := (Option.some.inj hit).symm
    subst out
    have sub (x : Int) (h : x=0) : x∈signValues [] := by simp [signValues,h]
    refine ⟨⟨?_,?_⟩,?_,by simp; omega⟩
    · intro h m
      have eq : h=singletonSignHull 0 := by simpa using m
      subst h
      exact ⟨fun x=>x=0,singleton_sign_hull_exact 0,sub⟩
    · intro x mem
      have eq : x=0 := by simpa [signValues] using mem
      exact ⟨singletonSignHull 0,List.mem_cons_self,fun y=>y=0,singleton_sign_hull_exact 0,eq,sub⟩
    · intro h m
      have eq : h=singletonSignHull 0 := by simpa using m
      subst h
      refine ⟨?_,Or.inl rfl⟩
      intro r rm mass
      change ¬((0:Int)< -(r.1:Int) ∧ -(r.1:Int)<0) ∧ ¬((0:Int)<(r.1:Int) ∧ (r.1:Int)<0)
      omega
  | cons w ws ih =>
    cases prior : signHullRun rs ws with
    | none => simp [signHullRun,prior] at hit
    | some hs =>
      have h : signHullStep rs w hs=some out := by simpa [signHullRun,prior] using hit
      exact sign_hull_step_sound (ih prior).1 h

theorem sign_hull_run_complete {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (zero : signedProfile rs (r.1:Int)=0)
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs) :
    ∃ out,signHullRun rs (bs.map Prod.snd)=some out := by
  induction bs with
  | nil => exact ⟨_,rfl⟩
  | cons d bs ih =>
    have tailFit : SampleFits rs bs := sample_fit_append_right (as:=[d]) unique fit
    obtain ⟨hs,hit⟩ := ih (List.nodup_cons.mp unique).2 tailFit
    obtain ⟨family,good,_⟩ := sign_hull_run_sound hit
    have shiftGood (v : Int) (move : v=d.2∨v= -d.2) (h : SignHullSummary) (hm : h∈hs) :
        PositiveHullUnbroken rs (shiftSignHull v h).1.1 (shiftSignHull v h).1.2 := by
      obtain ⟨P,exactH,sub⟩ := family.1 h hm
      exact shift_sign_hull_unbroken_of_fit hr mass zero unique fit exactH sub (good h hm).1 move
    have pass : (shiftSignHulls d.2 hs).all (fun h=>positiveHullCheck rs h.1.1 h.1.2)=true := by
      apply List.all_eq_true.mpr
      intro h hm
      apply (positive_hull_check_exact _ _ _).mpr
      change h∈hs.map (shiftSignHull d.2)++hs.map (shiftSignHull (-d.2)) at hm
      rcases List.mem_append.mp hm with a | a
      · obtain ⟨g,gm,rfl⟩ := List.mem_map.mp a
        exact shiftGood d.2 (Or.inl rfl) g gm
      · obtain ⟨g,gm,rfl⟩ := List.mem_map.mp a
        exact shiftGood (-d.2) (Or.inr rfl) g gm
    refine ⟨normalizeSignHulls rs (shiftSignHulls d.2 hs),?_⟩
    simp [signHullRun,hit,signHullStep,pass]

theorem sign_hull_run_product_affine {rs : Ramps} {bs : Charges} {out : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    (hit : signHullRun rs (bs.map Prod.snd)=some out)
    {a b : SignHullSummary} (ha : a∈out) (hb : b∈out) :
    PositiveHullUnbroken rs (signFieldMid a.1.1 b.1.1) (signFieldMid a.1.2 b.1.2) := by
  obtain ⟨family,good,_⟩ := sign_hull_run_sound hit
  obtain ⟨A,ea,sa⟩ := family.1 a ha
  obtain ⟨B,eb,sb⟩ := family.1 b hb
  exact sign_mid_product_unbroken unique fit (sa _ ea.1.1) (sa _ ea.1.2.1)
    (sb _ eb.1.1) (sb _ eb.1.2.1) (good a ha).1 (good b hb).1 (good a ha).2 (good b hb).2

#print axioms sign_hull_run_sound
#print axioms sign_hull_run_complete
#print axioms sign_hull_run_product_affine

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

