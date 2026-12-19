import ResidualColourPaletteBoundaryGateWitnessExchangeNative

/-! Replace an option only with one that covers every demand and every
compatible neighbor of the original. Cache the two tagged feature sets
before computing a minimum cover of the resulting preorder. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open Exchange.Quotient (Census Signature census signature)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

def tags (p : List Bool × Bool) : Clause Nat :=
  (p.1.zipIdx.filter Prod.fst).map (fun x => (x.2,p.2))

def features (p : Signature) : Clause Nat :=
  tags (p.1,true) ++ tags (p.2.map Bool.not,false)

def profile (p : Census × Lit) : Clause Nat := features (signature p)

def profiles (q : Census) : CNF Nat := q.2.2.map (fun l => profile (q,l))

def bank (q : Census) : List Row := (profiles q).zipIdx

def dominates (u v : Row) : Bool := v.1.all (fun tag => u.1.contains tag)

def roots (q : Census) : List Row := Roots.minimal dominates (bank q)

def kept (q : Census) : Clause Nat := (roots q).map (fun e => q.2.2.getD e.2 (0,false))

def narrowRow (p : Clause Nat × Clause Nat) : Clause Nat := (p.2.filter p.1.contains).dedup

def project (p : Oracle × CNF Nat) : CNF Nat :=
  let chosen := kept (census p)
  p.2.map (fun r => narrowRow (chosen,r))

def Replaces (q : Census) (y x : Lit) : Prop :=
  (∀ r ∈ q.2.1,x ∈ r → y ∈ r) ∧
  (∀ t ∈ q.2.2,conflict (q.1,x,t) = false → conflict (q.1,y,t) = false)

theorem tags_exact {xs : List Bool} {i : Nat} {b c : Bool} :
    (i,b) ∈ tags (xs,c) ↔ xs[i]? = some true ∧ b = c := by
  constructor
  · intro used
    obtain ⟨⟨v,k⟩,inTags,same⟩ := List.mem_map.mp used
    obtain ⟨member,test⟩ := List.mem_filter.mp inTags
    have index : k = i := congrArg Prod.fst same
    have bit : c = b := congrArg Prod.snd same
    subst i
    subst b
    change v = true at test
    subst v
    exact ⟨List.mem_zipIdx_iff_getElem?.mp member,rfl⟩
  · rintro ⟨found,rfl⟩
    exact List.mem_map.mpr ⟨(true,i),List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr found,rfl⟩,rfl⟩

theorem occurrence_tag {q : Census} {l : Lit} {i : Nat} :
    (i,true) ∈ profile (q,l) ↔ ∃ r, q.2.1[i]? = some r ∧ l ∈ r := by
  simp only [profile,features,signature,List.mem_append,tags_exact,Bool.true_eq_false,and_false,or_false,
    and_true,List.getElem?_map,Option.map_eq_some_iff,List.contains_iff_mem]

theorem compatible_tag {q : Census} {l : Lit} {i : Nat} :
    (i,false) ∈ profile (q,l) ↔ ∃ t, q.2.2[i]? = some t ∧ conflict (q.1,l,t) = false := by
  simp only [profile,features,signature,List.mem_append,tags_exact,Bool.false_eq_true,and_false,false_or,
    and_true,List.map_map,Function.comp_apply,List.getElem?_map,Option.map_eq_some_iff,Bool.not_eq_true']

theorem profile_exact {q : Census} {x y : Lit} :
    profile (q,x) ⊆ profile (q,y) ↔ Replaces q y x := by
  constructor
  · intro sub
    constructor
    · intro r hr hx
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hr
      have into := occurrence_tag.mp (sub (occurrence_tag.mpr ⟨r,atI,hx⟩))
      obtain ⟨u,found,hy⟩ := into
      exact Option.some.inj (found.symm.trans atI) ▸ hy
    · intro t ht hx
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨u,found,hy⟩ := compatible_tag.mp (sub (compatible_tag.mpr ⟨t,atI,hx⟩))
      exact Option.some.inj (found.symm.trans atI) ▸ hy
  · intro safe tag h
    obtain ⟨i,b⟩ := tag
    cases b with
    | false =>
      obtain ⟨t,atI,known⟩ := compatible_tag.mp h
      exact compatible_tag.mpr ⟨t,atI,safe.2 t (List.mem_of_getElem? atI) known⟩
    | true =>
      obtain ⟨r,atI,known⟩ := occurrence_tag.mp h
      exact occurrence_tag.mpr ⟨r,atI,safe.1 r (List.mem_of_getElem? atI) known⟩

theorem dominates_exact {u v : Row} : dominates u v = true ↔ v.1 ⊆ u.1 := by
  simp only [dominates,List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem dominates_refl (u : Row) : dominates u u = true :=
  dominates_exact.mpr (fun _ h => h)

theorem dominates_trans {u v w : Row} (first : dominates u v = true) (next : dominates v w = true) :
    dominates u w = true :=
  dominates_exact.mpr (fun _ h => dominates_exact.mp first (dominates_exact.mp next h))

theorem bank_exact {q : Census} {w : Row} :
    w ∈ bank q ↔ ∃ l, q.2.2[w.2]? = some l ∧ profile (q,l) = w.1 := by
  simp only [bank,profiles,List.mem_zipIdx_iff_getElem?,List.getElem?_map,Option.map_eq_some_iff]

theorem roots_cover (q : Census) : Roots.CoversBy dominates (bank q) (roots q) :=
  Roots.minimal_covers _ dominates_refl @dominates_trans

theorem roots_minimum {q : Census} {ds : List Row} (sub : ds ⊆ bank q)
    (cover : Roots.CoversBy dominates (bank q) ds) : (roots q).length ≤ ds.length :=
  Roots.minimal_minimum @dominates_trans sub cover

theorem kept_exact {q : Census} {x : Lit} :
    x ∈ kept q ↔ ∃ e ∈ roots q,q.2.2[e.2]? = some x := by
  constructor
  · intro hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,found,_⟩ := bank_exact.mp (Roots.minimal_subset dominates _ he)
    refine ⟨e,he,?_⟩
    simp only [List.getD_eq_getElem?_getD,found,Option.getD_some]
  · rintro ⟨e,he,same⟩
    exact List.mem_map.mpr ⟨e,he,by simp [List.getD_eq_getElem?_getD,same]⟩

theorem kept_subset (q : Census) : kept q ⊆ q.2.2 := by
  intro x used
  obtain ⟨r,_,found⟩ := kept_exact.mp used
  exact List.mem_of_getElem? found

theorem kept_replaces {q : Census} {x : Lit} (present : x ∈ q.2.2) :
    ∃ y ∈ kept q, Replaces q y x := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp present
  have w : (profile (q,x),i) ∈ bank q := bank_exact.mpr ⟨x,atI,rfl⟩
  obtain ⟨v,hv,above⟩ := roots_cover q _ w
  obtain ⟨y,found,same⟩ := bank_exact.mp (Roots.minimal_subset dominates _ hv)
  refine ⟨y,kept_exact.mpr ⟨v,hv,found⟩,profile_exact.mp ?_⟩
  rw [same]
  exact dominates_exact.mp above

theorem strict_removes {q : Census} {x y : Lit} (yHere : y ∈ q.2.2)
    (forward : Replaces q y x) (back : ¬ Replaces q x y) : x ∉ kept q := by
  intro retained
  obtain ⟨v,hv,found⟩ := kept_exact.mp retained
  obtain ⟨l,old,keys⟩ := bank_exact.mp (Roots.minimal_subset dominates _ hv)
  have same := Option.some.inj (found.symm.trans old)
  subst l
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp yHere
  let u : Row := (profile (q,y),i)
  have uHere : u ∈ bank q := bank_exact.mpr ⟨y,atI,rfl⟩
  have first : dominates u v = true := dominates_exact.mpr (by
    change v.1 ⊆ profile (q,y)
    rw [← keys]
    exact profile_exact.mpr forward)
  have reverse : dominates v u = false := Bool.eq_false_iff.mpr fun yes => back (profile_exact.mp (by
    rw [keys]
    exact dominates_exact.mp yes))
  exact (Roots.minimal_exact.mp hv).2 u uHere (Roots.strict_exact.mpr ⟨first,.inl reverse⟩)

theorem replaces_trans {q : Census} {x y z : Lit} (upper : Replaces q z y) (lower : Replaces q y x) :
    Replaces q z x :=
  ⟨fun r hr hx => upper.1 r hr (lower.1 r hr hx),
    fun l hl hx => upper.2 l hl (lower.2 l hl hx)⟩

theorem kept_eq_when_comparable {q : Census} {x y : Lit} (hx : x ∈ kept q) (hy : y ∈ kept q)
    (comparable : Replaces q y x) : y = x := by
  obtain ⟨u,hu,foundY⟩ := kept_exact.mp hy
  obtain ⟨v,hv,foundX⟩ := kept_exact.mp hx
  obtain ⟨oldY,atY,keyY⟩ := bank_exact.mp (Roots.minimal_subset dominates _ hu)
  obtain ⟨oldX,atX,keyX⟩ := bank_exact.mp (Roots.minimal_subset dominates _ hv)
  have matchY := Option.some.inj (atY.symm.trans foundY)
  have matchX := Option.some.inj (atX.symm.trans foundX)
  subst oldY
  subst oldX
  have edge : dominates u v = true := by
    apply dominates_exact.mpr
    rw [← keyY,← keyX]
    exact profile_exact.mpr comparable
  have same := Roots.minimal_class_unique (rs := profiles q) hu hv edge
  rw [same] at foundY
  exact Option.some.inj (foundY.symm.trans foundX)

theorem narrowRow_exact {p : Clause Nat × Clause Nat} {l : Lit} :
    l ∈ narrowRow p ↔ l ∈ p.2 ∧ l ∈ p.1 := by simp [narrowRow]

theorem narrowRow_sublist (p : Clause Nat × Clause Nat) : (narrowRow p).Sublist p.2 :=
  (List.dedup_sublist _).trans List.filter_sublist

theorem project_width {p : Oracle × CNF Nat} {k : Nat} (width : ∀ r ∈ p.2,r.length ≤ k) :
    ∀ r ∈ project p,r.length ≤ k := by
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  exact (narrowRow_sublist _).length_le.trans (width old used)

theorem project_binary_of_two {p : Oracle × CNF Nat}
    (covered : ∀ r ∈ p.2,∃ a ∈ (census p).2.2,∃ b ∈ (census p).2.2,
      ∀ l ∈ r,Replaces (census p) a l ∨ Replaces (census p) b l) :
    ∀ r ∈ project p,r.length ≤ 2 := by
  intro r hr
  obtain ⟨old,found,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,ha,b,hb,two⟩ := covered old found
  obtain ⟨u,hu,aboveA⟩ := kept_replaces ha
  obtain ⟨v,hv,aboveB⟩ := kept_replaces hb
  let short := narrowRow (kept (census p),old)
  have sub : short ⊆ [u,v] := by
    intro l used
    obtain ⟨oldRow,chosen⟩ := narrowRow_exact.mp used
    rcases two l oldRow with left | right
    · exact List.mem_cons.mpr (.inl (kept_eq_when_comparable chosen hu (replaces_trans aboveA left)).symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr
        (kept_eq_when_comparable chosen hv (replaces_trans aboveB right)).symm)
  exact (List.nodup_dedup _).length_le_of_subset sub

theorem dominates_equality_width (p : Oracle × CNF Nat) {r : Clause Nat} (used : r ∈ p.2) :
    (narrowRow (kept (census p),r)).length ≤
      (Exchange.Quotient.projectRow (Exchange.Quotient.representatives (census p),r)).length := by
  classical
  let q := census p
  let short := narrowRow (kept q,r)
  let equal := Exchange.Quotient.projectRow (Exchange.Quotient.representatives q,r)
  have found (x : ↥short.toFinset) :
      ∃ y : ↥equal.toFinset, signature (q,x.1) = signature (q,y.1) := by
    obtain ⟨here,selected⟩ := narrowRow_exact.mp (List.mem_toFinset.mp x.2)
    have original : x.1 ∈ q.2.2 := kept_subset q selected
    obtain ⟨y,hy,same⟩ := Exchange.Quotient.representative_exists (q := q) original
    have inRow : y ∈ r := List.contains_iff_mem.mp
      (((Exchange.Quotient.signature_exact.mp same).1 r used).symm.trans (List.contains_iff_mem.mpr here))
    exact ⟨⟨y,List.mem_toFinset.mpr (Exchange.Quotient.projectRow_exact.mpr ⟨inRow,hy⟩)⟩,same⟩
  let mapRoot (x : ↥short.toFinset) : ↥equal.toFinset := (found x).choose
  have injective : Function.Injective mapRoot := by
    intro x y same
    apply Subtype.ext
    have xs := (found x).choose_spec
    have ys := (found y).choose_spec
    have profilesEqual : signature (q,y.1) = signature (q,x.1) :=
      ys.trans ((congrArg (fun e : ↥equal.toFinset => signature (q,e.1)) same).symm.trans xs.symm)
    have relate : Replaces q x.1 y.1 := profile_exact.mp (by
      have keys := congrArg features profilesEqual
      change profile (q,y.1) = profile (q,x.1) at keys
      rw [keys])
    exact kept_eq_when_comparable (narrowRow_exact.mp (List.mem_toFinset.mp y.2)).2
      (narrowRow_exact.mp (List.mem_toFinset.mp x.2)).2 relate
  have size : short.toFinset.card ≤ equal.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mapRoot injective
  have unique : short.Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup unique]
  exact size.trans (List.toFinset_card_le equal)

theorem binary_when_equality_binary (p : Oracle × CNF Nat)
    (small : ∀ r ∈ Exchange.Quotient.project p,r.length ≤ 2) :
    ∀ r ∈ project p,r.length ≤ 2 := by
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  exact (dominates_equality_width p used).trans (small _ (List.mem_map_of_mem used))

private theorem reverse_compatible {b : CNF Nat} (thin : Binary b) {l m : Lit}
    (clear : conflict (build b,l,m) = false) : conflict (build b,m,l) = false := by
  obtain ⟨a,base,pins⟩ := (pair_compatible thin l m).mp clear
  exact (pair_compatible thin m l).mpr ⟨a,base,fun x hx =>
    pins x (by simpa [List.mem_cons,or_comm] using hx)⟩

theorem project_exact {b rows : CNF Nat} (thin : Binary b) :
    (b ++ project (build b,rows)).Satisfiable ↔ (b ++ rows).Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨base,projected⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans ok)
    have truth : rows.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have short := (CNF.eval_eq_true_iff ..).mp projected _ (List.mem_map_of_mem hr)
      obtain ⟨l,chosen,value⟩ := (Clause.eval_eq_true_iff ..).mp short
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(narrowRow_exact.mp chosen).1,value⟩
    exact ⟨a,by simp [CNF.eval_append,base,truth]⟩
  · rintro ⟨a,ok⟩
    obtain ⟨base,original⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans ok)
    let q := census (build b,rows)
    let marked (y : Lit) : Prop := ∃ x ∈ q.2.2,a x.1 = x.2 ∧ Replaces q y x
    classical
    let pins := (kept q).filter (fun l => Decidable.decide (marked l))
    have hitRows : covers (project (build b,rows),pins) = true := by
      apply covers_exact.mpr
      intro r hr
      obtain ⟨old,found,rfl⟩ := List.mem_map.mp hr
      obtain ⟨l,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp original _ found)
      have inAlphabet : l ∈ q.2.2 := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨old,found,here⟩)
      obtain ⟨y,retained,good⟩ := kept_replaces (q := q) inAlphabet
      exact ⟨y,narrowRow_exact.mpr ⟨good.1 old found here,retained⟩,
        List.mem_filter.mpr ⟨retained,decide_eq_true ⟨l,inAlphabet,on,good⟩⟩⟩
    have compatible : clashes (build b,pins) = false := by
      apply conflict_free_iff.mpr
      intro l hl m hm
      obtain ⟨lRet,inL⟩ := List.mem_filter.mp hl
      obtain ⟨mRet,inM⟩ := List.mem_filter.mp hm
      obtain ⟨x,hx,onX,px⟩ : marked l := of_decide_eq_true inL
      obtain ⟨y,hy,onY,py⟩ : marked m := of_decide_eq_true inM
      have fitsOriginal : BinaryClauseMinimum.Model b [y,x] := ⟨a,base,by
        intro z membership
        rcases List.mem_cons.mp membership with rfl | right
        · exact onY
        · obtain rfl := List.mem_singleton.mp right
          exact onX⟩
      have first := py.2 x hx ((pair_compatible thin y x).mpr fitsOriginal)
      exact px.2 m (kept_subset q mRet) (reverse_compatible thin first)
    exact cover_extends thin ⟨a,base⟩ hitRows compatible

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance