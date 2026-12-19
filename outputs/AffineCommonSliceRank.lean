import AffineIntersectionRank

/-! A common affine observation can use exactly those denials whose normal
space it contains. This gives a rank certificate independent of the labels of
the observed signals. -/
namespace AffineCommonSliceRank

open AffineIntersectionRank AffineScopeJoin AffinePivotDefect Module

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module F₂ V]

def FiberDenial (U S : Submodule F₂ V) (target : Section S) (x : Witness V) : Prop :=
  ∀ y : Witness V, y.comp U.subtype = x.comp U.subtype → y.comp S.subtype = target

omit [DecidableEq I] in
theorem fiber_denial_exact (U S : Submodule F₂ V) (target : Section S) (x : Witness V) :
    FiberDenial U S target x ↔ S ≤ U ∧ x.comp S.subtype = target := by
  constructor
  · intro covered
    have fits := covered x rfl
    refine ⟨?_,fits⟩
    by_contra absent
    obtain ⟨v,here,there⟩ := IsConcreteLE.not_le_iff_exists.mp absent
    obtain ⟨d,nonzero,vanishes⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (R := F₂) there inferInstance
    have same : (x+d).comp U.subtype = x.comp U.subtype := by
      ext u
      have inMap : d u.val ∈ U.map d := Submodule.mem_map.mpr ⟨u.val,u.property,rfl⟩
      have zero : d u.val = 0 := by simpa [vanishes] using inMap
      change x u.val + d u.val = x u.val
      rw [zero,add_zero]
    have still := covered (x+d) same
    have atV := (LinearMap.congr_fun still (⟨v,here⟩ : S)).trans
      (LinearMap.congr_fun fits (⟨v,here⟩ : S)).symm
    change x v + d v = x v at atV
    exact nonzero (add_left_cancel (atV.trans (add_zero _).symm))
  · rintro ⟨includes,fits⟩ y same
    ext v
    exact (LinearMap.congr_fun same ⟨v.val,includes v.property⟩).trans (LinearMap.congr_fun fits v)

def Covers (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I) : Prop :=
  ∀ x : Witness V, ∃ i ∈ all, hits S target i x

def CommonCover (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I)
    (U : Submodule F₂ V) : Prop :=
  ∀ x : Witness V, ∃ i ∈ all, FiberDenial U (S i) (target i) x

omit [DecidableEq I] in
theorem common_cover_exact (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I)
    (U : Submodule F₂ V) :
    CommonCover S target all U ↔
      ∃ sub ⊆ all, scope S sub ≤ U ∧ Covers S target sub := by
  classical
  constructor
  · intro h
    let sub := all.filter fun i => S i ≤ U
    refine ⟨sub,Finset.filter_subset _ _,Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
    intro x
    obtain ⟨i,hi,ok⟩ := h x
    obtain ⟨inc,hit⟩ := (fiber_denial_exact U (S i) (target i) x).mp ok
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,inc⟩,hit⟩
  · rintro ⟨sub,inc,within,cover⟩ x
    obtain ⟨i,hi,hit⟩ := cover x
    exact ⟨i,inc hi,(fiber_denial_exact U (S i) (target i) x).mpr
      ⟨(Finset.le_sup (f := S) hi).trans within,hit⟩⟩

def PrivatePoints (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I) : Prop :=
  ∀ i ∈ all, ∃ x : Witness V, ∀ j ∈ all, hits S target j x → j = i

omit [DecidableEq I] in
theorem private_cover_exact (S : Scopes I V) (target : (i : I) → Section (S i)) (all : Finset I)
    (U : Submodule F₂ V) (privatePoints : PrivatePoints S target all) :
    CommonCover S target all U ↔ scope S all ≤ U ∧ Covers S target all := by
  rw [common_cover_exact]
  constructor
  · rintro ⟨sub,inside,within,cover⟩
    have same : all ⊆ sub := by
      intro i hi
      obtain ⟨x,privateAt⟩ := privatePoints i hi
      obtain ⟨j,hj,hit⟩ := cover x
      have shall := privateAt j (inside hj) hit
      exact shall ▸ hj
    exact ⟨(scope_mono S same).trans within,fun x => by
      obtain ⟨i,hi,hit⟩ := cover x
      exact ⟨i,inside hi,hit⟩⟩
  · rintro ⟨within,cover⟩
    exact ⟨all,fun _ h => h,within,cover⟩

omit [DecidableEq I] in
theorem rank_cap_exact [FiniteDimensional F₂ V] (S : Scopes I V)
    (target : (i : I) → Section (S i)) (all : Finset I) (k : Nat) :
    (∃ U : Submodule F₂ V, finrank F₂ U ≤ k ∧ CommonCover S target all U) ↔
      ∃ sub ⊆ all, finrank F₂ (scope S sub) ≤ k ∧ Covers S target sub := by
  constructor
  · rintro ⟨U,rank,cover⟩
    obtain ⟨sub,inc,within,covered⟩ := (common_cover_exact S target all U).mp cover
    exact ⟨sub,inc,(Submodule.finrank_mono within).trans rank,covered⟩
  · rintro ⟨sub,inc,rank,covered⟩
    exact ⟨scope S sub,rank,(common_cover_exact S target all _).mpr ⟨sub,inc,le_rfl,covered⟩⟩

omit [DecidableEq I] in
theorem minimum_rank [FiniteDimensional F₂ V] (S : Scopes I V)
    (target : (i : I) → Section (S i)) (all : Finset I) (k : Nat)
    (cover : Covers S target all) (privatePoints : PrivatePoints S target all) :
    (∃ U : Submodule F₂ V, finrank F₂ U ≤ k ∧ CommonCover S target all U) ↔
      finrank F₂ (scope S all) ≤ k := by
  constructor
  · rintro ⟨U,h,ok⟩
    exact (Submodule.finrank_mono ((private_cover_exact S target all U privatePoints).mp ok).1).trans h
  · intro h
    exact ⟨scope S all,h,(private_cover_exact S target all _ privatePoints).mpr ⟨le_rfl,cover⟩⟩

end AffineCommonSliceRank

#print axioms AffineCommonSliceRank.fiber_denial_exact
#print axioms AffineCommonSliceRank.rank_cap_exact
#print axioms AffineCommonSliceRank.minimum_rank
