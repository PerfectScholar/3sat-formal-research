import ResidualPhaseChoicePair

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL
open BinaryAffine (Lit blocked)

def Unique (s : State) : Prop := (s.1.map Prod.snd).Nodup

def Model (s : State) : Prop :=
  ∃ w : Nat → Lit,
    (∀ r ∈ s.1, w r.2 ∈ r.1) ∧
    ∀ r ∈ s.1, ∀ d ∈ s.1, r.2 ≠ d.2 → allowed s.2 (offer r (w r.2)) (offer d (w d.2)) = true

theorem eq_of_id {rows : List Domain} (unique : (rows.map Prod.snd).Nodup) {p q : Domain}
    (hp : p ∈ rows) (hq : q ∈ rows) (same : p.2 = q.2) : p = q := by
  induction rows with
  | nil => simp at hp
  | cons r rs ih =>
    have keep := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hp with eq | hp
    · subst p
      rcases List.mem_cons.mp hq with eq | hq
      · exact eq.symm
      · exact (keep.1 (same.symm ▸ List.mem_map_of_mem hq)).elim
    · rcases List.mem_cons.mp hq with eq | hq
      · subst q
        exact (keep.1 (same ▸ List.mem_map_of_mem hp)).elim
      · exact ih keep.2 hp hq

private theorem contract_unique {s : State} {r : Domain} (unique : Unique s) : Unique (contract s r) := by
  change (((others s.1 r).map (restrict s.2 r)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

private theorem supportAll {rel : Relation} {r d : Domain} (no : touches rel r d ≠ true)
    {a b : Lit} (ha : a ∈ r.1) (hb : b ∈ d.1) : allowed rel (offer r a) (offer d b) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro miss
  exact no (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,by simp [miss]⟩⟩)

theorem contract_exact {s : State} {r : Domain} (unique : Unique s) (live : r ∈ s.1)
    (nonempty : r.1 ≠ []) (small : eligible s r = true) :
    Model (contract s r) ↔ Model s := by
  let rest := others s.1 r
  let near := neighbors s.2 r rest
  let rel := cut s.2 r near
  have nearShort : near.length ≤ 2 := of_decide_eq_true small
  have keep {d : Domain} (h : d ∈ rest) : d ∈ s.1 ∧ d.2 ≠ r.2 := by
    simpa only [bne_iff_ne] using List.mem_filter.mp h
  have record {d : Domain} (h : d ∈ s.1) (neq : d.2 ≠ r.2) : d ∈ rest :=
    List.mem_filter.mpr ⟨h,bne_iff_ne.mpr neq⟩
  have nears {d : Domain} (h : d ∈ near) : d ∈ rest := (List.mem_filter.mp h).1
  have nearIDs : (near.map Prod.snd).Nodup := ((List.filter_sublist.trans
    (List.filter_sublist (l := s.1))).map Prod.snd).nodup unique
  change Model (rest.map (restrict s.2 r),rel) ↔ _
  constructor
  · rintro ⟨w,domains,links⟩
    have chosen (d : Domain) (h : d ∈ rest) : w d.2 ∈ d.1 ∧ support s.2 r (offer d (w d.2)) = true :=
      List.mem_filter.mp (domains (restrict s.2 r d) (List.mem_map_of_mem h))
    have paired (p q : Domain) (hp : p ∈ rest) (hq : q ∈ rest) (diff : p.2 ≠ q.2) :
        allowed rel (offer p (w p.2)) (offer q (w q.2)) = true :=
      links (restrict s.2 r p) (List.mem_map_of_mem hp) (restrict s.2 r q) (List.mem_map_of_mem hq) diff
    have localSupport : ∃ a ∈ r.1,
        ∀ d ∈ near, allowed s.2 (offer r a) (offer d (w d.2)) = true := by
      rcases shape : near with _ | ⟨p,_ | ⟨q,_ | ⟨e,tail⟩⟩⟩
      · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
        exact ⟨a,ha,by simp⟩
      · have hp : p ∈ near := by simp [shape]
        obtain ⟨a,ha,edge⟩ := List.any_eq_true.mp (chosen p (nears hp)).2
        refine ⟨a,ha,fun t ht => ?_⟩
        cases List.mem_singleton.mp ht
        exact edge
      · have hp : p ∈ near := by simp [shape]
        have hq : q ∈ near := by simp [shape]
        have diff : p.2 ≠ q.2 := by simpa [shape] using nearIDs
        have edge := paired p q (nears hp) (nears hq) diff
        change allowed (cut s.2 r near) _ _ = true at edge
        rw [shape] at edge
        have pass := ((allowed_filtered s.2 r p q _ _).mp edge).2
        have both : joint s.2 r (offer p (w p.2)) (offer q (w q.2)) = true := by
          simpa [keepEdge,between,offer] using pass
        obtain ⟨a,ha,test⟩ := List.any_eq_true.mp both
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
        refine ⟨a,ha,fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | later
        · exact left
        · cases List.mem_singleton.mp later
          exact right
      · simp [shape] at nearShort
    obtain ⟨a,ha,joins⟩ := localSupport
    have linkBack (d : Domain) (hd : d ∈ rest) : allowed s.2 (offer r a) (offer d (w d.2)) = true := by
      by_cases touch : touches s.2 r d = true
      · exact joins d (List.mem_filter.mpr ⟨hd,touch⟩)
      · exact supportAll touch ha (chosen d hd).1
    let ans := Function.update w r.2 a
    have atR : ans r.2 = a := by simp [ans]
    have stays (d : Domain) (neq : d.2 ≠ r.2) : ans d.2 = w d.2 := Function.update_of_ne neq _ _
    refine ⟨ans,?_,?_⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · have eq : d = r := eq_of_id unique hd live same
        simpa only [eq,atR] using ha
      · rw [stays d same]
        exact (chosen d (record hd same)).1
    · intro p hp q hq diff
      by_cases pId : p.2 = r.2
      · have eq : p = r := eq_of_id unique hp live pId
        subst p
        rw [atR,stays q (Ne.symm diff)]
        exact linkBack q (record hq (Ne.symm diff))
      · by_cases qId : q.2 = r.2
        · have eq : q = r := eq_of_id unique hq live qId
          subst q
          rw [stays p diff,atR,allowed_symm]
          exact linkBack p (record hp diff)
        · rw [stays p pId,stays q qId]
          exact allowed_sublist (cut_sublist s.2 r near) (paired p q (record hp pId) (record hq qId) diff)
  · rintro ⟨w,domains,links⟩
    have pair (d : Domain) (hd : d ∈ rest) : allowed s.2 (offer r (w r.2)) (offer d (w d.2)) = true :=
      links r live d (keep hd).1 (Ne.symm (keep hd).2)
    refine ⟨w,?_,?_⟩
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      exact List.mem_filter.mpr ⟨domains p (keep hp).1,List.any_eq_true.mpr ⟨w r.2,domains r live,pair p hp⟩⟩
    · intro d hd e he diff
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      change allowed (cut s.2 r near) (offer p (w p.2)) (offer q (w q.2)) = true
      have base := links p (keep hp).1 q (keep hq).1 diff
      rcases near with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
      · exact base
      · exact base
      · apply (allowed_filtered ..).mpr
        refine ⟨base,?_⟩
        have joined : joint s.2 r (offer p (w p.2)) (offer q (w q.2)) = true :=
          List.any_eq_true.mpr ⟨w r.2,domains r live,Bool.and_eq_true_iff.mpr ⟨pair p hp,pair q hq⟩⟩
        simp [keepEdge,joined]
      · exact base

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : emptyDomain s = true
  · simp only [advance,empty,ite_true,iff_self,and_true]
    exact unique
  cases h : pick s with
  | none => simpa [advance,empty,h] using unique
  | some r =>
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr
      ⟨r,List.mem_of_find?_eq_some h,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,h]
    exact ⟨contract_unique unique,contract_exact unique (List.mem_of_find?_eq_some h) nonempty (List.find?_some h)⟩

theorem sweep_exact {s : State} (unique : Unique s) : Model (sweep s) ↔ Model s := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact (invariant _).2

theorem residual_exact {s : State} {b : Bool} (done : decideResidual s = some b) : b = true ↔ ¬ Model s := by
  unfold decideResidual at done
  split at done
  · rename_i empty
    have eq := (Option.some.inj done).symm
    obtain ⟨r,hr,no⟩ := List.any_eq_true.mp empty
    have nil : r.1 = [] := List.isEmpty_iff.mp no
    have noModel : ¬ Model s := by
      rintro ⟨w,provided,_⟩
      have atR := provided r hr
      rw [nil] at atR
      exact List.not_mem_nil atR
    simp [eq,noModel]
  · split at done
    · rename_i nil
      have eq := (Option.some.inj done).symm
      have empty : s.1 = [] := List.isEmpty_iff.mp nil
      have yes : Model s := ⟨fun _ => (0,false),by simp [empty],by simp [empty]⟩
      simp [eq,yes]
    · contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.contract_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.sweep_exact
