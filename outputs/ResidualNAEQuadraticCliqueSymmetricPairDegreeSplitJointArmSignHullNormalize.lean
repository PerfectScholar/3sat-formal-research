import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullSummary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def SignHullIn (P : Int → Prop) (h : SignHullSummary) : Prop :=
  ∃ Q,SignHullExact Q h ∧ ∀ x,Q x → P x

def SignHullHit (P : Int → Prop) (h : SignHullSummary) (x : Int) : Prop :=
  ∃ Q,SignHullExact Q h ∧ Q x ∧ ∀ y,Q y → P y

def SignHullFamily (P : Int → Prop) (hs : List SignHullSummary) : Prop :=
  (∀ h∈hs,SignHullIn P h) ∧ ∀ x,P x → ∃ h∈hs,SignHullHit P h x

def signHullInKey (ks : List Int) (k : Nat) (h : SignHullSummary) : Bool :=
  signKnotIndex ks h.1.1==k

def mergeSignHullList : List SignHullSummary → Option SignHullSummary
  | []=>none
  | h::hs=>some ((mergeSignHullList hs).elim h (mergeSignHull h))

def groupedSignHull (ks : List Int) (k : Nat) (hs : List SignHullSummary) : Option SignHullSummary :=
  mergeSignHullList (hs.filter (signHullInKey ks k))

def normalizeSignHulls (rs : Ramps) (hs : List SignHullSummary) : List SignHullSummary :=
  let ks := positiveSignKnots rs
  (List.range (ks.length+1)).flatMap fun k=>
    (groupedSignHull ks k hs).elim [] splitSignHull

theorem merge_sign_hull_list_none {hs : List SignHullSummary} (h : mergeSignHullList hs=none) : hs=[] := by
  cases hs with
  | nil => rfl
  | cons a hs => simp [mergeSignHullList] at h

theorem merge_sign_hull_in {P : Int → Prop} {a b : SignHullSummary}
    (ha : SignHullIn P a) (hb : SignHullIn P b) : SignHullIn P (mergeSignHull a b) := by
  obtain ⟨A,ea,suba⟩ := ha
  obtain ⟨B,eb,subb⟩ := hb
  exact ⟨fun x=>A x∨B x,merge_sign_hull_exact ea eb,fun x h=>h.elim (suba x) (subb x)⟩

theorem merge_sign_hull_hit {P : Int → Prop} {a b : SignHullSummary} {x : Int}
    (ha : SignHullIn P a) (hb : SignHullIn P b)
    (hit : SignHullHit P a x∨SignHullHit P b x) : SignHullHit P (mergeSignHull a b) x := by
  rcases hit with h | h
  · obtain ⟨A,ea,ax,sa⟩ := h
    obtain ⟨B,eb,sb⟩ := hb
    exact ⟨fun y=>A y∨B y,merge_sign_hull_exact ea eb,Or.inl ax,fun y h=>h.elim (sa y) (sb y)⟩
  · obtain ⟨A,ea,sa⟩ := ha
    obtain ⟨B,eb,bx,sb⟩ := h
    exact ⟨fun y=>A y∨B y,merge_sign_hull_exact ea eb,Or.inr bx,fun y h=>h.elim (sa y) (sb y)⟩

theorem merge_sign_hull_list_sound {P : Int → Prop} {hs : List SignHullSummary} {out : SignHullSummary}
    (all : ∀ h∈hs,SignHullIn P h) (hit : mergeSignHullList hs=some out) :
    SignHullIn P out ∧ ∀ x,(∃ h∈hs,SignHullHit P h x) → SignHullHit P out x := by
  induction hs generalizing out with
  | nil => simp [mergeSignHullList] at hit
  | cons h hs ih =>
    have head := all h List.mem_cons_self
    have tail : ∀ a∈hs,SignHullIn P a := fun a hm=>all a (List.mem_cons_of_mem _ hm)
    cases rest : mergeSignHullList hs with
    | none =>
      have eq : h=out := by simpa [mergeSignHullList,rest] using hit
      subst out
      have empty := merge_sign_hull_list_none rest
      subst hs
      refine ⟨head,?_⟩
      intro x hitx
      obtain ⟨p,pm,px⟩ := hitx
      have eq : p= h := by simpa using pm
      exact eq ▸ px
    | some prev =>
      have eq : mergeSignHull h prev=out := by simpa [mergeSignHullList,rest] using hit
      subst out
      obtain ⟨old,cover⟩ := ih tail rest
      refine ⟨merge_sign_hull_in head old,?_⟩
      intro x hitx
      obtain ⟨p,pm,px⟩ := hitx
      apply merge_sign_hull_hit head old
      rcases List.mem_cons.mp pm with rfl | mem
      · exact Or.inl px
      · exact Or.inr (cover x ⟨p,mem,px⟩)

theorem merge_sign_hull_list_unbroken {rs : Ramps} {k : Nat} {hs : List SignHullSummary}
    {out : SignHullSummary}
    (all : ∀ h∈hs,PositiveHullUnbroken rs h.1.1 h.1.2 ∧ signHullInKey (positiveSignKnots rs) k h=true)
    (hit : mergeSignHullList hs=some out) :
    PositiveHullUnbroken rs out.1.1 out.1.2 ∧ signHullInKey (positiveSignKnots rs) k out=true := by
  induction hs generalizing out with
  | nil => simp [mergeSignHullList] at hit
  | cons h hs ih =>
    have head := all h List.mem_cons_self
    cases rest : mergeSignHullList hs with
    | none =>
      have eq : h=out := by simpa [mergeSignHullList,rest] using hit
      exact eq ▸ head
    | some prev =>
      have eq : mergeSignHull h prev=out := by simpa [mergeSignHullList,rest] using hit
      subst out
      obtain ⟨good,old⟩ := ih (fun a hm=>all a (List.mem_cons_of_mem _ hm)) rest
      have hk : signKnotIndex (positiveSignKnots rs) h.1.1=k := beq_iff_eq.mp head.2
      have pk : signKnotIndex (positiveSignKnots rs) prev.1.1=k := beq_iff_eq.mp old
      refine ⟨positive_hull_merge_same_key head.1 good (hk.trans pk.symm),?_⟩
      unfold signHullInKey mergeSignHull
      by_cases le : h.1.1 ≤ prev.1.1
      · simp [min_eq_left le,hk]
      · simp [min_eq_right (by omega : prev.1.1 ≤ h.1.1),pk]

theorem sign_hull_key_bound (rs : Ramps) (h : SignHullSummary) :
    signKnotIndex (positiveSignKnots rs) h.1.1 < (positiveSignKnots rs).length+1 := by
  unfold signKnotIndex
  have n := List.length_filter_le (fun k=>decide (k ≤ h.1.1)) (positiveSignKnots rs)
  omega

theorem normalize_sign_hulls_sound {rs : Ramps} {P : Int → Prop} {hs : List SignHullSummary}
    (family : SignHullFamily P hs) (unbroken : ∀ h∈hs,PositiveHullUnbroken rs h.1.1 h.1.2) :
    SignHullFamily P (normalizeSignHulls rs hs) ∧
      ∀ h∈normalizeSignHulls rs hs,PositiveHullUnbroken rs h.1.1 h.1.2 ∧
        (h.1.1=h.1.2∨∃ x,P x ∧ h.1.1<x ∧ x<h.1.2) := by
  let ks := positiveSignKnots rs
  have output (h : SignHullSummary) (mem : h∈normalizeSignHulls rs hs) :
      ∃ k merged, groupedSignHull ks k hs=some merged ∧ h∈splitSignHull merged := by
    obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp mem
    change h∈(groupedSignHull ks k hs).elim [] splitSignHull at hm
    cases r : groupedSignHull ks k hs with
    | none => simp [r] at hm
    | some merged => exact ⟨k,merged,r,by simpa [r] using hm⟩
  have localGood (k : Nat) (merged : SignHullSummary) (hit : groupedSignHull ks k hs=some merged) :
      SignHullIn P merged ∧ PositiveHullUnbroken rs merged.1.1 merged.1.2 := by
    have all : ∀ h∈hs.filter (signHullInKey ks k),SignHullIn P h := fun h hm=>family.1 h (List.mem_filter.mp hm).1
    have good : ∀ h∈hs.filter (signHullInKey ks k),PositiveHullUnbroken rs h.1.1 h.1.2 ∧
        signHullInKey ks k h=true := fun h hm=>⟨unbroken h (List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2⟩
    exact ⟨(merge_sign_hull_list_sound all hit).1,(merge_sign_hull_list_unbroken good hit).1⟩
  have each (h : SignHullSummary) (mem : h∈normalizeSignHulls rs hs) :
      SignHullIn P h ∧ PositiveHullUnbroken rs h.1.1 h.1.2 ∧
        (h.1.1=h.1.2∨∃ x,P x ∧ h.1.1<x ∧ x<h.1.2) := by
    obtain ⟨k,merged,hit,hm⟩ := output h mem
    obtain ⟨⟨Q,exactM,sub⟩,good⟩ := localGood k merged hit
    obtain ⟨W,exactH,subH,rich⟩ := split_sign_hull_exact exactM hm
    have pass : PositiveHullUnbroken rs h.1.1 h.1.2 := by
      cases split : merged.2 with
      | none =>
        have eq : h=merged := by simpa [splitSignHull,split] using hm
        exact eq ▸ good
      | some xs =>
        have m : h∈xs.map singletonSignHull := by simpa [splitSignHull,split] using hm
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
        intro r rm mass
        change ¬(x< -(r.1:Int) ∧ -(r.1:Int)<x) ∧ ¬(x<(r.1:Int) ∧ (r.1:Int)<x)
        omega
    exact ⟨⟨W,exactH,fun _ h=>sub _ (subH _ h)⟩,pass,rich.imp id (fun ⟨x,wx,lo,hi⟩=>⟨x,sub _ (subH _ wx),lo,hi⟩)⟩
  refine ⟨⟨fun h hm=>(each h hm).1,?_⟩,fun h hm=>(each h hm).2⟩
  intro x hx
  obtain ⟨h,hm,xh⟩ := family.2 x hx
  let k := signKnotIndex ks h.1.1
  have key : signHullInKey ks k h=true := by simp [signHullInKey,k]
  have included : h∈hs.filter (signHullInKey ks k) := List.mem_filter.mpr ⟨hm,key⟩
  cases found : groupedSignHull ks k hs with
  | none =>
    have empty := merge_sign_hull_list_none found
    rw [empty] at included
    contradiction
  | some merged =>
    have all : ∀ a∈hs.filter (signHullInKey ks k),SignHullIn P a := fun a am=>family.1 a (List.mem_filter.mp am).1
    obtain ⟨Q,exactM,qx,sub⟩ := (merge_sign_hull_list_sound all found).2 x ⟨h,included,xh⟩
    obtain ⟨out,om,W,exactO,wx,subW⟩ := split_sign_hull_covers exactM qx
    refine ⟨out,?_,W,exactO,wx,fun y wy=>sub y (subW y wy)⟩
    apply List.mem_flatMap.mpr
    refine ⟨k,List.mem_range.mpr (sign_hull_key_bound rs h),?_⟩
    change out∈(groupedSignHull ks k hs).elim [] splitSignHull
    simpa [found] using om

theorem sign_hull_normalize_width {rs : Ramps} {P : Int → Prop} {hs : List SignHullSummary}
    (family : SignHullFamily P hs) :
    (normalizeSignHulls rs hs).length ≤ 2*((positiveSignKnots rs).length+1) := by
  let ks := positiveSignKnots rs
  have bound (k : Nat) : ((groupedSignHull ks k hs).elim [] splitSignHull).length ≤ 2 := by
    cases h : groupedSignHull ks k hs with
    | none => simp
    | some merged =>
      have all : ∀ a∈hs.filter (signHullInKey ks k),SignHullIn P a := fun a am=>family.1 a (List.mem_filter.mp am).1
      obtain ⟨Q,exactM,_⟩ := (merge_sign_hull_list_sound all h).1
      cases e : merged.2 with
      | none => simp [splitSignHull,e]
      | some xs =>
        have s := exactM.2
        rw [e] at s
        simpa [splitSignHull,e] using s.2.1
  change ((List.range (ks.length+1)).flatMap fun k=>(groupedSignHull ks k hs).elim [] splitSignHull).length ≤ _
  have cap (ls : List Nat) : (ls.flatMap fun k=>(groupedSignHull ks k hs).elim [] splitSignHull).length ≤ 2*ls.length := by
    induction ls with
    | nil => simp
    | cons k ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one := bound k
      omega
  simpa using cap (List.range (ks.length+1))

#print axioms merge_sign_hull_list_sound
#print axioms merge_sign_hull_list_unbroken
#print axioms normalize_sign_hulls_sound
#print axioms sign_hull_normalize_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

