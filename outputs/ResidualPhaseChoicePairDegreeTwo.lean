import ResidualPhaseChoicePairInput

/-! Eliminating a vertex of a path or cycle keeps every remaining conflict degree at most two. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL

def DegreeTwo (s : State) : Prop := ∀ r ∈ s.1, eligible s r = true

theorem touches_symm (rel : Relation) (p q : Domain) : touches rel p q = touches rel q p := by
  apply Bool.eq_iff_iff.mpr
  simp only [touches,List.any_eq_true]
  exact ⟨fun ⟨x,hx,y,hy,fail⟩ => ⟨y,hy,x,hx,by simpa only [allowed_symm rel (offer q y) (offer p x)] using fail⟩,
    fun ⟨y,hy,x,hx,fail⟩ => ⟨x,hx,y,hy,by simpa only [allowed_symm rel (offer p x) (offer q y)] using fail⟩⟩

private theorem cut_creates_only_between {rel : Relation} {r : Domain} {near : List Domain}
    {x y : Choice} (was : allowed rel x y = true) (gone : allowed (cut rel r near) x y = false) :
    ∃ p q,near = [p,q] ∧ between p q x y = true := by
  rcases near with _ | ⟨p,_ | ⟨q,_ | ⟨z,tail⟩⟩⟩
  · exact (Bool.false_ne_true (gone.symm.trans was)).elim
  · exact (Bool.false_ne_true (gone.symm.trans was)).elim
  · refine ⟨p,q,rfl,?_⟩
    by_contra no
    have kept : keepEdge rel r p q (x,y) = true := by simp [keepEdge,Bool.eq_false_iff.mpr no]
    have still := (allowed_filtered rel r p q x y).mpr ⟨was,kept⟩
    exact Bool.false_ne_true (gone.symm.trans still)
  · exact (Bool.false_ne_true (gone.symm.trans was)).elim

private theorem mem_others {rows : List Domain} {r d : Domain} :
    d ∈ others rows r ↔ d ∈ rows ∧ d.2 ≠ r.2 := by
  simp [others,List.mem_filter]

private theorem mem_neighbors {rel : Relation} {r d : Domain} {rows : List Domain} :
    d ∈ neighbors rel r rows ↔ d ∈ rows ∧ touches rel r d = true :=
  List.mem_filter

theorem contract_touch_source {s : State} {r p q : Domain} (unique : Unique s)
    (hp : p ∈ others s.1 r) (hq : q ∈ others s.1 r)
    (new : touches (contract s r).2 (restrict s.2 r p) (restrict s.2 r q) = true) :
    touches s.2 p q = true ∨
      (p ∈ neighbors s.2 r (others s.1 r) ∧ q ∈ neighbors s.2 r (others s.1 r)) := by
  let near := neighbors s.2 r (others s.1 r)
  by_cases old : touches s.2 p q = true
  · exact Or.inl old
  · apply Or.inr
    obtain ⟨x,hx,picks⟩ := List.any_eq_true.mp new
    obtain ⟨y,hy,fail⟩ := List.any_eq_true.mp picks
    have before : allowed s.2 (offer p x) (offer q y) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro impossible
      exact old (List.any_eq_true.mpr ⟨x,(restrict_sublist ..).subset hx,List.any_eq_true.mpr
        ⟨y,(restrict_sublist ..).subset hy,by simp [impossible]⟩⟩)
    have gone : allowed (cut s.2 r near) (offer p x) (offer q y) = false :=
      (Bool.not_eq_true' _).mp fail
    obtain ⟨a,b,shape,betweenAB⟩ := cut_creates_only_between before gone
    have ha : a ∈ near := by simp [shape]
    have hb : b ∈ near := by simp [shape]
    have own {x z : Domain} (hx : x ∈ others s.1 r) (hz : z ∈ near) (eq : x.2 = z.2) : x ∈ near := by
      have same := eq_of_id unique (mem_others.mp hx).1 (mem_others.mp (mem_neighbors.mp hz).1).1 eq
      exact same.symm ▸ hz
    have ids : (p.2 = a.2 ∧ q.2 = b.2) ∨ (p.2 = b.2 ∧ q.2 = a.2) := by
      simpa [between,offer] using betweenAB
    rcases ids with ⟨one,two⟩ | ⟨one,two⟩
    · exact ⟨own hp ha one,own hq hb two⟩
    · exact ⟨own hp hb one,own hq ha two⟩

private theorem contracted_unique {s : State} {r : Domain} (unique : Unique s) : Unique (contract s r) := by
  change (((others s.1 r).map (restrict s.2 r)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem contract_degreeTwo {s : State} {r : Domain} (unique : Unique s) (degree : DegreeTwo s)
    (live : r ∈ s.1) : DegreeTwo (contract s r) := by
  classical
  intro dest hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
  let shrink := restrict s.2 r
  let near := neighbors s.2 r (others s.1 r)
  let before := neighbors s.2 p (others s.1 p)
  let kept := others before r
  let added := if p ∈ near then others near p else []
  let after := neighbors (contract s r).2 (shrink p) (others (contract s r).1 (shrink p))
  have cover : after ⊆ (kept ++ added).map shrink := by
    intro v hv
    obtain ⟨inOther,touch⟩ := mem_neighbors.mp hv
    obtain ⟨occupied,neq⟩ := mem_others.mp inOther
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp occupied
    apply List.mem_map_of_mem
    rcases contract_touch_source unique hp hq touch with old | ⟨one,two⟩
    · exact List.mem_append_left _ (mem_others.mpr
        ⟨mem_neighbors.mpr ⟨mem_others.mpr ⟨(mem_others.mp hq).1,neq⟩,old⟩,(mem_others.mp hq).2⟩)
    · have active : p ∈ near := one
      have member : q ∈ others near p := mem_others.mpr ⟨two,neq⟩
      apply List.mem_append_right
      change q ∈ if p ∈ near then others near p else []
      rwa [ite_eq_left active]
  have afterND : after.Nodup :=
    (List.Nodup.of_map Prod.snd (contracted_unique (r := r) unique)).filter _ |>.filter _
  have count := afterND.length_le_of_subset cover
  rw [List.length_map,List.length_append] at count
  have bound : before.length ≤ 2 := of_decide_eq_true (degree p (mem_others.mp hp).1)
  have kept_le : kept.length ≤ before.length := List.length_filter_le ..
  have capacity : kept.length + added.length ≤ 2 := by
    by_cases attached : p ∈ near
    · have prev : r ∈ before := mem_neighbors.mpr
        ⟨mem_others.mpr ⟨live,(mem_others.mp hp).2.symm⟩,
          (touches_symm s.2 r p).symm ▸ (mem_neighbors.mp attached).2⟩
      have fewer : kept.length < before.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨r,prev,by simp⟩
      have added_lt : (others near p).length < near.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨p,attached,by simp⟩
      have near_le : near.length ≤ 2 := of_decide_eq_true (degree r live)
      simp only [added,attached,ite_true]
      omega
    · simpa [added,attached] using kept_le.trans bound
  exact decide_eq_true (count.trans capacity)

theorem advance_degreeTwo {s : State} (unique : Unique s) (degree : DegreeTwo s) : DegreeTwo (advance s) := by
  by_cases empty : emptyDomain s = true
  · simpa only [advance,empty,ite_true] using degree
  cases picked : pick s with
  | none => simpa [advance,empty,picked] using degree
  | some r =>
    rw [advance,ite_eq_right empty,picked]
    exact contract_degreeTwo unique degree (List.mem_of_find?_eq_some picked)

theorem sweep_decides_degreeTwo {s : State} (unique : Unique s) (degree : DegreeTwo s) :
    ∃ b,decideResidual (sweep s) = some b := by
  have inv (n : Nat) : Unique (advance^[n] s) ∧ DegreeTwo (advance^[n] s) := by
    induction n with
    | zero => exact ⟨unique,degree⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(advance_exact ih.1).1,advance_degreeTwo ih.1 ih.2⟩
  have final : DegreeTwo (sweep s) := (inv s.1.length).2
  rcases sweep_terminal s with empty | none
  · exact ⟨true,by simp only [decideResidual,empty,ite_true]⟩
  · have noRows : (sweep s).1 = [] := by
      by_contra no
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ no
      exact (List.find?_eq_none.mp none) r hr (final r hr)
    cases blocked : emptyDomain (sweep s)
    · exact ⟨false,by simp [decideResidual,blocked,noRows]⟩
    · exact ⟨true,by simp [decideResidual,blocked]⟩

theorem run_decides_degreeTwo {table rows : CNF Nat} (degree : DegreeTwo (start table rows)) :
    ∃ b,run table rows = some b := by
  by_cases blocked : BinaryAffine.blocked table [] = true
  · exact ⟨true,by simp [run,blocked]⟩
  · obtain ⟨b,out⟩ := sweep_decides_degreeTwo (start_unique table rows) degree
    exact ⟨b,by simpa [run,blocked] using out⟩

end CanonicalResidual.ProjectionWidth.ChoicePair
