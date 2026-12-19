import ResidualPhaseChoiceMatchingRefutationStore

/-! Compile a denied triple of row offers into one three-option witness row.
A witness picks a coordinate at which the original choices differ. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)

abbrev Numbered := List (Entry × Nat)

def selector : List Lit := [(0,true),(1,true),(2,true)]

def cutoff (ds : List Domain) : Nat := (ds.map Prod.snd).foldl max 0 + 1

def numbered (ds : List Domain) (bad : List Entry) : Numbered := bad.zipIdx (cutoff ds)

def newRows (nt : Numbered) : List Domain := nt.map fun t => (selector,t.2)

def lookup (nt : Numbered) (id : Nat) : Option Entry :=
  (nt.find? (fun t => t.2 == id)).map Prod.fst

def target (t : Entry) (x : Lit) : Choice :=
  if x.1 == 0 then t.1 else if x.1 == 1 then t.2.1 else t.2.2

def permits (rel : Relation) (nt : Numbered) (a b : Choice) : Bool :=
  match lookup nt a.1,lookup nt b.1 with
  | none,none => allowed rel a b
  | some t,none => b != target t a.2
  | none,some t => a != target t b.2
  | some _,some _ => true

def build (rel : Relation) (nt : Numbered) (ds : List Domain) : Relation :=
  let pool := options ds
  pool.flatMap fun a => (pool.filter (permits rel nt a)).map (a,·)

def compile (s : State) (bad : List Entry) : State :=
  let nt := numbered s.1 bad
  let ds := s.1 ++ newRows nt
  (ds,build s.2 nt ds)

def Offered (s : State) (t : Entry) : Prop :=
  t.1 ∈ options s.1 ∧ t.2.1 ∈ options s.1 ∧ t.2.2 ∈ options s.1

def Avoids (w : Nat → Lit) (t : Entry) : Prop :=
  w t.1.1 ≠ t.1.2 ∨ w t.2.1.1 ≠ t.2.1.2 ∨ w t.2.2.1 ≠ t.2.2.2

def Fits (s : State) (w : Nat → Lit) : Prop :=
  (∀ d ∈ s.1, w d.2 ∈ d.1) ∧
  ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
    allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true

def pick (w : Nat → Lit) (t : Entry) : Lit :=
  if w t.1.1 != t.1.2 then (0,true)
  else if w t.2.1.1 != t.2.1.2 then (1,true) else (2,true)

set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

private theorem le_fold_max (xs : List Nat) (z : Nat) :
    z ≤ xs.foldl max z ∧ ∀ a ∈ xs, a ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    change z ≤ xs.foldl max (max z x) ∧ ∀ a ∈ x :: xs, a ≤ xs.foldl max (max z x)
    obtain ⟨initial,rest⟩ := ih (max z x)
    refine ⟨(le_max_left z x).trans initial,?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | more
    · exact (le_max_right z a).trans initial
    · exact rest a more

theorem old_below {ds : List Domain} {d : Domain} (hd : d ∈ ds) : d.2 < cutoff ds :=
  Nat.lt_succ_of_le ((le_fold_max _ 0).2 _ (List.mem_map_of_mem hd))

theorem at_or_above {ds : List Domain} {bad : List Entry} {t : Entry × Nat}
    (ht : t ∈ numbered ds bad) : cutoff ds ≤ t.2 := by
  have listed : t.2 ∈ (numbered ds bad).map Prod.snd := List.mem_map_of_mem ht
  rw [numbered,List.zipIdx_map_snd] at listed
  obtain ⟨i,_,eq⟩ := List.mem_range'.mp listed
  omega

private theorem ids_unique (ds : List Domain) (bad : List Entry) :
    ((numbered ds bad).map Prod.snd).Nodup := by
  rw [numbered,List.zipIdx_map_snd]
  exact List.nodup_range' _

theorem lookup_owner {ds : List Domain} {bad : List Entry} {t : Entry × Nat}
    (ht : t ∈ numbered ds bad) : lookup (numbered ds bad) t.2 = some t.1 := by
  unfold lookup
  cases found : (numbered ds bad).find? (fun k => k.2 == t.2) with
  | none => exact ((List.find?_eq_none.mp found) t ht (by simp)).elim
  | some foundT =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun k : Entry × Nat => k.2 == t.2) found)
    have eq := List.inj_on_of_nodup_map (ids_unique ds bad) (List.mem_of_find?_eq_some found) ht same
    simp [eq]

theorem lookup_old {ds : List Domain} (bad : List Entry) {d : Domain} (hd : d ∈ ds) :
    lookup (numbered ds bad) d.2 = none := by
  unfold lookup
  have no : (numbered ds bad).find? (fun t => t.2 == d.2) = none := by
    apply List.find?_eq_none.mpr
    intro t ht equal
    have same : t.2 = d.2 := beq_iff_eq.mp equal
    have bound := at_or_above ht
    have below := old_below hd
    omega
  simp [no]

theorem compile_unique {s : State} (unique : Unique s) (bad : List Entry) : Unique (compile s bad) := by
  change ((s.1 ++ newRows (numbered s.1 bad)).map Prod.snd).Nodup
  simp only [List.map_append,newRows,List.map_map,Function.comp_def]
  refine List.nodup_append.mpr ⟨unique,ids_unique _ _,?_⟩
  intro id old id' fresh equal
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp old
  obtain ⟨t,ht,same⟩ := List.mem_map.mp fresh
  have below := old_below hd
  have above := at_or_above ht
  omega

theorem permits_symm (rel : Relation) (nt : Numbered) (a b : Choice) :
    permits rel nt a b = permits rel nt b a := by
  cases ha : lookup nt a.1 <;> cases hb : lookup nt b.1 <;> simp [permits,ha,hb,allowed_symm]

private theorem edge_build {rel : Relation} {nt : Numbered} {ds : List Domain} {a b : Choice} :
    (a,b) ∈ build rel nt ds ↔ a ∈ options ds ∧ b ∈ options ds ∧ permits rel nt a b = true := by
  simp only [build,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha,b',⟨hb,yes⟩,rfl,rfl⟩
    exact ⟨ha,hb,yes⟩
  · rintro ⟨ha,hb,yes⟩
    exact ⟨a,ha,b,⟨hb,yes⟩,rfl,rfl⟩

theorem allowed_build {rel : Relation} {nt : Numbered} {ds : List Domain} {a b : Choice}
    (ha : a ∈ options ds) (hb : b ∈ options ds) :
    allowed (build rel nt ds) a b = true ↔ permits rel nt a b = true := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,edge_build,ha,hb,true_and]
  rw [permits_symm rel nt b a]
  simp

private theorem fresh_entry {ds : List Domain} {bad : List Entry} {t : Entry}
    (hit : t ∈ bad) : ∃ k, (t,k) ∈ numbered ds bad := by
  have listed : t ∈ (numbered ds bad).map Prod.fst := by simpa [numbered] using hit
  obtain ⟨⟨x,k⟩,seen,rfl⟩ := List.mem_map.mp listed
  exact ⟨k,seen⟩

private theorem entry_source {ds : List Domain} {bad : List Entry} {t : Entry × Nat}
    (ht : t ∈ numbered ds bad) : t.1 ∈ bad := by
  simpa [numbered] using List.mem_map_of_mem (f := Prod.fst) ht

private theorem target_live {s : State} {t : Entry} (live : Offered s t) (x : Lit) :
    target t x ∈ options s.1 := by
  rcases live with ⟨a,b,c⟩
  unfold target
  split
  · exact a
  · split
    · exact b
    · exact c

private theorem targets_equal {w : Nat → Lit} {t : Entry} (all : ¬ Avoids w t) (x : Lit) :
    w (target t x).1 = (target t x).2 := by
  simp only [Avoids,not_or,not_ne_iff] at all
  unfold target
  split
  · exact all.1
  · split
    · exact all.2.1
    · exact all.2.2

private theorem pick_live (w : Nat → Lit) (t : Entry) : pick w t ∈ selector := by
  unfold pick
  split
  · simp [selector]
  · split <;> simp [selector]

private theorem pick_diff {w : Nat → Lit} {t : Entry} (avoid : Avoids w t) :
    w (target t (pick w t)).1 ≠ (target t (pick w t)).2 := by
  unfold pick
  split
  · rename_i a
    simpa [target] using (bne_iff_ne.mp a)
  · rename_i a
    split
    · rename_i b
      simpa [target] using (bne_iff_ne.mp b)
    · rename_i b
      simp only [bne_iff_ne,not_ne_iff] at a b
      simpa [Avoids,target,a,b] using avoid

theorem restrict_witness {s : State} {bad : List Entry} (offered : ∀ t ∈ bad, Offered s t)
    {w : Nat → Lit} (sat : Fits (compile s bad) w) : Fits s w ∧ ∀ t ∈ bad, Avoids w t := by
  let nt := numbered s.1 bad
  let ds := s.1 ++ newRows nt
  let rel := build s.2 nt ds
  change Fits (ds,rel) w at sat
  obtain ⟨choices,links⟩ := sat
  have old (d : Domain) (hd : d ∈ s.1) : d ∈ ds := List.mem_append_left _ hd
  have key (d : Domain) (hd : d ∈ ds) : offer d (w d.2) ∈ options ds :=
    offer_mem hd (choices d hd)
  refine ⟨⟨fun d hd => choices d (old d hd),?_⟩,?_⟩
  · intro d hd e he apart
    have pair := (allowed_build (key d (old d hd)) (key e (old e he))).mp (links d (old d hd) e (old e he) apart)
    have a : lookup nt d.2 = none := lookup_old bad hd
    have b : lookup nt e.2 = none := lookup_old bad he
    simpa only [permits,offer,a,b] using pair
  · intro t ht
    by_contra all
    obtain ⟨k,active⟩ := fresh_entry (ds := s.1) ht
    let extra : Domain := (selector,k)
    have extraLive : extra ∈ ds := List.mem_append_right _ (List.mem_map_of_mem active)
    let wanted := target t (w k)
    have live : wanted ∈ options s.1 := target_live (offered t ht) (w k)
    obtain ⟨d,hd,hx⟩ := List.mem_flatMap.mp live
    obtain ⟨x,_,picked⟩ := List.mem_map.mp hx
    have sameId : d.2 = wanted.1 := congrArg Prod.fst picked
    have equal : offer d (w d.2) = wanted := by
      refine Prod.ext sameId ?_
      change w d.2 = wanted.2
      rw [sameId]
      exact targets_equal all (w k)
    have apart : extra.2 ≠ d.2 := Nat.ne_of_gt ((old_below hd).trans_le (at_or_above active))
    have pair := (allowed_build (key extra extraLive) (key d (old d hd))).mp
      (links extra extraLive d (old d hd) apart)
    have fresh : lookup nt k = some t := lookup_owner active
    have prior : lookup nt d.2 = none := lookup_old bad hd
    have yes : (offer d (w d.2) != wanted) = true := by
      simpa only [permits,offer,extra,fresh,prior,wanted] using pair
    exact (bne_iff_ne.mp yes) equal

def extendValue (s : State) (bad : List Entry) (w : Nat → Lit) (i : Nat) : Lit :=
  ((lookup (numbered s.1 bad) i).map (pick w)).getD (w i)

theorem extend_value_old {s : State} {bad : List Entry} (w : Nat → Lit) {d : Domain} (hd : d ∈ s.1) :
    extendValue s bad w d.2 = w d.2 := by
  simp [extendValue,lookup_old bad hd]

theorem extend_value_numbered {s : State} {bad : List Entry} (w : Nat → Lit)
    {t : Entry × Nat} (ht : t ∈ numbered s.1 bad) :
    extendValue s bad w t.2 = pick w t.1 := by
  simp [extendValue,lookup_owner ht]

theorem extend_value_fits {s : State} {bad : List Entry} {w : Nat → Lit}
    (fit : Fits s w) (avoids : ∀ t ∈ bad, Avoids w t) :
    Fits (compile s bad) (extendValue s bad w) := by
  let nt := numbered s.1 bad
  let ds := s.1 ++ newRows nt
  let rel := build s.2 nt ds
  let v := extendValue s bad w
  change Fits (ds,rel) v
  obtain ⟨choices,links⟩ := fit
  have old {d : Domain} (hd : d ∈ s.1) : v d.2 = w d.2 := by
    exact extend_value_old w hd
  have auxiliary {t : Entry × Nat} (h : t ∈ nt) : v t.2 = pick w t.1 := by
    exact extend_value_numbered w h
  have entries (d : Domain) (hd : d ∈ ds) : v d.2 ∈ d.1 := by
    rcases List.mem_append.mp hd with base | added
    · simpa only [old base] using choices d base
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp added
      rw [auxiliary ht]
      exact pick_live w t.1
  have mixed {d : Domain} (hd : d ∈ s.1) {t : Entry × Nat} (ht : t ∈ nt) :
      permits s.2 nt (offer d (v d.2)) (offer (selector,t.2) (v t.2)) = true := by
    have diff := pick_diff (avoids t.1 (entry_source ht))
    have notSame : offer d (w d.2) ≠ target t.1 (pick w t.1) := by
      intro eq
      have id : d.2 = (target t.1 (pick w t.1)).1 := congrArg Prod.fst eq
      have val : w d.2 = (target t.1 (pick w t.1)).2 := congrArg Prod.snd eq
      exact diff (id ▸ val)
    have oldKey : lookup nt d.2 = none := lookup_old bad hd
    have newKey : lookup nt t.2 = some t.1 := lookup_owner ht
    change permits s.2 nt (offer d (v d.2)) (t.2,v t.2) = true
    simpa only [old hd,auxiliary ht,permits,offer,oldKey,newKey] using (bne_iff_ne.mpr notSame)
  refine ⟨entries,?_⟩
  intro d hd e he apart
  apply (allowed_build (offer_mem hd (entries d hd)) (offer_mem he (entries e he))).mpr
  rcases List.mem_append.mp hd with hd | hd <;> rcases List.mem_append.mp he with he | he
  · have a : lookup nt d.2 = none := lookup_old bad hd
    have b : lookup nt e.2 = none := lookup_old bad he
    simpa only [old hd,old he,permits,offer,a,b] using links d hd e he apart
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact mixed hd ht
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    rw [permits_symm]
    exact mixed he ht
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    have a : lookup nt p.2 = some p.1 := lookup_owner hp
    have b : lookup nt q.2 = some q.1 := lookup_owner hq
    simp only [permits,offer,a,b]


theorem extend_witness {s : State} {bad : List Entry} {w : Nat → Lit}
    (fit : Fits s w) (avoids : ∀ t ∈ bad, Avoids w t) :
    ∃ v, Fits (compile s bad) v ∧ ∀ d ∈ s.1, v d.2 = w d.2 :=
  ⟨extendValue s bad w,extend_value_fits fit avoids,fun _ hd => extend_value_old w hd⟩

theorem compile_exact {s : State} {bad : List Entry} (offered : ∀ t ∈ bad, Offered s t) :
    Model (compile s bad) ↔ ∃ w, Fits s w ∧ ∀ t ∈ bad, Avoids w t := by
  constructor
  · rintro ⟨w,entries,edges⟩
    exact ⟨w,restrict_witness offered ⟨entries,edges⟩⟩
  · rintro ⟨w,entries,safe⟩
    obtain ⟨v,⟨chosen,edges⟩,_⟩ := extend_witness entries safe
    exact ⟨v,chosen,edges⟩

theorem three_options_per_denial (s : State) (bad : List Entry) :
    ((compile s bad).1.drop s.1.length).map (fun d => d.1.length) = bad.map (fun _ => 3) := by
  change ((s.1 ++ newRows (numbered s.1 bad)).drop s.1.length).map _ = _
  rw [List.drop_left]
  simp only [newRows,numbered,List.map_map,Function.comp_def,selector,List.length_cons,List.length_nil]
  change (bad.zipIdx (cutoff s.1)).map ((fun _ : Entry => 3) ∘ Prod.fst) = _
  rw [← List.map_map,List.zipIdx_map_fst]

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial
