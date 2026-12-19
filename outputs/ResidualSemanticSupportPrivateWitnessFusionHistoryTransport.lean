import ResidualSemanticSupportPrivateWitnessFusionHistoryQuotient

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History

open Join (Holds Satisfiable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

theorem merge_matches {es fs : Layout} {a b a' b' : Entry} (same : SamePartition es fs)
    (left : Matches a a') (right : Matches b b') :
    SamePartition (merge es a b) (merge fs a' b') := by
  have forward {xs ys : Layout} {u v u' v' : Entry} (paired : SamePartition xs ys)
      (l : Matches u u') (r : Matches v v') :
      ∀ x ∈ merge xs u v, ∃ y ∈ merge ys u' v', Matches x y := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | survives
    · refine ⟨mergeHead ys u' v',List.mem_cons_self,l.leader,?_⟩
      intro c
      change c ∈ u.1 ++ v.1 ↔ c ∈ u'.1 ++ v'.1
      simp only [List.mem_append,l.source c,r.source c]
    · obtain ⟨before,offL,offR⟩ := mem_kept.mp survives
      obtain ⟨y,hy,on⟩ := paired.1 x before
      have noL : key y ≠ key u' := fun e => offL (on.leader.trans (e.trans l.leader.symm))
      have noR : key y ≠ key v' := fun e => offR (on.leader.trans (e.trans r.leader.symm))
      exact ⟨y,List.mem_cons_of_mem _ (mem_kept.mpr ⟨hy,noL,noR⟩),on⟩
  exact ⟨forward same left right,forward (partition_symm same) (matches_symm left) (matches_symm right)⟩

private theorem candidate_order {a b : Entry} (h : candidate (a.2,b.2) = true) : key a < key b := by
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem matched_candidate {es fs : Layout} {a b a' b' : Entry} (ev : Valid es) (fv : Valid fs)
    (same : SamePartition es fs) (ha : a ∈ es) (hb : b ∈ es)
    (ha' : a' ∈ fs) (hb' : b' ∈ fs) (l : Matches a a') (r : Matches b b')
    (h : candidate (a.2,b.2) = true) : candidate (a'.2,b'.2) = true := by
  have lt := candidate_order h
  rw [l.leader,r.leader] at lt
  have nonempty : Sparse.shared a.2.1 b.2.1 ≠ [] := by
    simp only [candidate,Bool.and_eq_true] at h
    intro empty
    simp [empty] at h
  obtain ⟨v,inBoth⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨onL,onR⟩ := Sparse.mem_shared.mp inBoth
  have next : v ∈ Sparse.shared a'.2.1 b'.2.1 := Sparse.mem_shared.mpr
    ⟨(matched_scope ev fv same ha ha' l v).mp onL,(matched_scope ev fv same hb hb' r v).mp onR⟩
  have live : (Sparse.shared a'.2.1 b'.2.1).isEmpty = false := by
    cases shape : Sparse.shared a'.2.1 b'.2.1 with
    | nil => simp [shape] at next
    | cons x xs => rfl
  have increasing : a'.2.2 < b'.2.2 := lt
  simp [candidate,increasing,live]

theorem matching_offer {es fs : Layout} (ev : Valid es) (fv : Valid fs) (same : SamePartition es fs)
    {p : Job} (hp : p ∈ Forecast.offers (state es)) :
    ∃ q ∈ Forecast.offers (state fs), p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 ∧
      bits (replace (state es) p) = bits (replace (state fs) q) := by
  obtain ⟨listed,eligible⟩ := List.mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_proposals.mp listed
  obtain ⟨a,ha,aEq⟩ := List.mem_map.mp l
  obtain ⟨b,hb,bEq⟩ := List.mem_map.mp r
  obtain ⟨a',ha',left⟩ := same.1 a ha
  obtain ⟨b',hb',right⟩ := same.1 b hb
  have atP : (a.2,b.2) = p := Prod.ext aEq bEq
  have ok : candidate (a.2,b.2) = true := atP.symm ▸ eligible
  have next := matched_candidate ev fv same ha hb ha' hb' left right ok
  refine ⟨(a'.2,b'.2),List.mem_filter.mpr ⟨mem_proposals.mpr
    ⟨List.mem_map.mpr ⟨a',ha',rfl⟩,List.mem_map.mpr ⟨b',hb',rfl⟩⟩,next⟩,
    (congrArg Prod.snd aEq).symm.trans left.leader,(congrArg Prod.snd bEq).symm.trans right.leader,?_⟩
  rw [← atP,← merge_state,← merge_state]
  exact partition_bits (merge_valid ev ha hb (candidate_order ok))
    (merge_valid fv ha' hb' (candidate_order next)) (merge_matches same left right)

theorem partition_count {es fs : Layout} (ev : Valid es) (fv : Valid fs) (same : SamePartition es fs) :
    (state es).length = (state fs).length := by
  have equivalent : ∀ v, v ∈ (state es).map Prod.snd ↔ v ∈ (state fs).map Prod.snd := by
    have transfer {as bs : Layout} (eq : SamePartition as bs) (k : Nat)
        (h : k ∈ (state as).map Prod.snd) : k ∈ (state bs).map Prod.snd := by
      obtain ⟨x,live,keyed⟩ := List.mem_map.mp h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp live
      obtain ⟨f,hf,on⟩ := eq.1 e he
      exact List.mem_map.mpr ⟨f.2,List.mem_map.mpr ⟨f,hf,rfl⟩,on.leader.symm.trans keyed⟩
    exact fun k => ⟨transfer same k,transfer (partition_symm same) k⟩
  have eq := (List.perm_ext_iff_of_nodup ev.1 fv.1).mpr equivalent
  simpa only [List.length_map] using eq.length_eq

def elementary (ts : State) : Option Bool :=
  if ts.any (fun e => e.1.2.isEmpty) then some false
  else if ts.length ≤ 1 then some true else none

theorem elementary_exact {ts : State} {b : Bool} (hit : elementary ts = some b) :
    b = true ↔ Satisfiable (eraseKeys ts) := by
  have rows : (eraseKeys ts).any (fun t => t.2.isEmpty) = ts.any (fun e => e.1.2.isEmpty) := by
    simp only [eraseKeys,List.any_map,Function.comp_def]
  by_cases empty : ts.any (fun e => e.1.2.isEmpty) = true
  · apply Join.finish_exact
    simpa [elementary,Join.finish,rows,empty] using hit
  · have small : ts.length ≤ 1 := by
      by_contra no
      simp [elementary,empty,no] at hit
    have dedup : (eraseKeys ts).dedup.length ≤ 1 :=
      (List.dedup_sublist _).length_le.trans (by simpa [eraseKeys] using small)
    apply Join.finish_exact
    simpa [elementary,Join.finish,empty,small,dedup,rows] using hit

private theorem empty_iff_no_model (f : Join.Factor) :
    f.2.isEmpty = true ↔ ¬ ∃ a, Holds a f := by
  constructor
  · rintro empty ⟨m,w,hw,_⟩
    exact List.not_mem_nil ((List.isEmpty_iff.mp empty) ▸ hw)
  · intro apart
    apply List.isEmpty_iff.mpr
    by_contra alive
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ alive
    exact apart ⟨w.contains,w,hw,fun _ _ => rfl⟩

theorem partition_elementary {es fs : Layout} (ev : Valid es) (fv : Valid fs)
    (same : SamePartition es fs) : elementary (state es) = elementary (state fs) := by
  have empty {as bs : Layout} (av : Valid as) (bv : Valid bs) (eq : SamePartition as bs)
      (h : (state as).any (fun e => e.1.2.isEmpty) = true) :
      (state bs).any (fun e => e.1.2.isEmpty) = true := by
    obtain ⟨cell,live,zero⟩ := List.any_eq_true.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp live
    obtain ⟨b,hb,paired⟩ := eq.1 a ha
    have impossible := (empty_iff_no_model a.2.1).mp zero
    have zeroB := (empty_iff_no_model b.2.1).mpr (fun ⟨m,holds⟩ =>
      impossible ⟨m,(matched_table av bv eq ha hb paired m).mpr holds⟩)
    exact List.any_eq_true.mpr ⟨b.2,List.mem_map.mpr ⟨b,hb,rfl⟩,zeroB⟩
  have agree : (state es).any (fun e => e.1.2.isEmpty) = (state fs).any (fun e => e.1.2.isEmpty) :=
    Bool.eq_iff_iff.mpr ⟨empty ev fv same,empty fv ev (partition_symm same)⟩
  simp only [elementary,agree,partition_count ev fv same]

inductive BoundedRoute (cap : Nat) : Layout → Bool → Prop where
  | done {es b} : bits (state es) ≤ cap → elementary (state es) = some b → BoundedRoute cap es b
  | step {es a b result} : bits (state es) ≤ cap → a ∈ es → b ∈ es → candidate (a.2,b.2) = true →
      BoundedRoute cap (merge es a b) result → BoundedRoute cap es result

theorem bounded_route_exact {cap : Nat} {es : Layout} {b : Bool}
    (valid : Valid es) (route : BoundedRoute cap es b) : b = true ↔ Satisfiable (eraseKeys (state es)) := by
  induction route with
  | done _ hit => exact elementary_exact hit
  | step _ ha hb legal _ ih =>
    have order := candidate_order legal
    have next := ih (merge_valid valid ha hb order)
    rw [merge_state] at next
    exact next.trans (replace_exact valid.1
      ⟨List.mem_map.mpr ⟨_,ha,rfl⟩,List.mem_map.mpr ⟨_,hb,rfl⟩,Nat.ne_of_lt order⟩)

theorem route_transfer {cap : Nat} {es fs : Layout} {b : Bool}
    (ev : Valid es) (fv : Valid fs) (same : SamePartition es fs) (route : BoundedRoute cap es b) :
    BoundedRoute cap fs b := by
  induction route generalizing fs with
  | done small result =>
    exact .done (partition_bits ev fv same ▸ small) ((partition_elementary ev fv same).symm.trans result)
  | step small ha hb test _ ih =>
    obtain ⟨a',ha',left⟩ := same.1 _ ha
    obtain ⟨b',hb',right⟩ := same.1 _ hb
    have next := matched_candidate ev fv same ha hb ha' hb' left right test
    exact .step (partition_bits ev fv same ▸ small) ha' hb' next
      (ih (merge_valid ev ha hb (candidate_order test)) (merge_valid fv ha' hb' (candidate_order next))
        (merge_matches same left right))

theorem partition_routes {cap : Nat} {es fs : Layout} {b : Bool}
    (ev : Valid es) (fv : Valid fs) (same : SamePartition es fs) :
    BoundedRoute cap es b ↔ BoundedRoute cap fs b :=
  ⟨route_transfer ev fv same,route_transfer fv ev (partition_symm same)⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History
