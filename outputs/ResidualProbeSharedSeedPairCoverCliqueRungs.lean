import ResidualProbeSharedSeedPairCoverEliminateEntry

/-! Compress two matching-linked cliques by recording which row may still omit a vertex. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery readWeight weightedWithin)

def labels (rs : Edges) : List Nat := rs.flatMap fun e => [e.1,e.2]

def left (rs : Edges) : List Nat := rs.map Prod.fst

def right (rs : Edges) : List Nat := rs.map Prod.snd

def lane (ns : List Nat) : Edges :=
  ns.flatMap fun x => (ns.filter fun y => x != y).map (fun y => (x,y))

def graph (rs : Edges) : Edges := lane (left rs) ++ lane (right rs) ++ rs

def menus : Edges → Bool → Bool → List (Finset Nat)
  | [], _, _ => [∅]
  | e::rs, a, b =>
      menus rs a b ++
      (if a then (menus rs false b).map (insert e.1) else []) ++
      (if b then (menus rs a false).map (insert e.2) else [])

abbrev Values := Nat × (Nat × Nat)

def update (prices : Nat × Nat) (old : Values) : Values :=
  (max old.1 prices.1, max old.2.1 prices.2,
    max old.2.2 (max (prices.1 + old.2.1) (prices.2 + old.1)))

def values (prices : Edges) : Values := prices.foldr update (0,0,0)

def value (s : Values) : Bool → Bool → Nat
  | false, false => 0
  | true, false => s.1
  | false, true => s.2.1
  | true, true => s.2.2

def weigh (w : Nat → Nat) (rs : Edges) : Edges :=
  rs.map fun e => (w e.1,w e.2)

def Best (w : Nat → Nat) (offers : List (Finset Nat)) (n : Nat) : Prop :=
  (∃ s ∈ offers, ∑ x ∈ s, w x = n) ∧ ∀ s ∈ offers, ∑ x ∈ s, w x ≤ n

theorem labels_left {rs : Edges} {x : Nat} (hx : x ∈ left rs) : x ∈ labels rs := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem labels_right {rs : Edges} {x : Nat} (hx : x ∈ right rs) : x ∈ labels rs := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem fresh_head {e : Nat × Nat} {rs : Edges} (h : (labels (e::rs)).Nodup) :
    e.1 ≠ e.2 ∧ e.1 ∉ labels rs ∧ e.2 ∉ labels rs ∧ (labels rs).Nodup := by
  change (e.1::e.2::labels rs).Nodup at h
  simpa [List.nodup_cons,not_or,and_assoc] using h

theorem menus_subset {rs : Edges} {a b : Bool} {s : Finset Nat} (used : s ∈ menus rs a b) :
    s ⊆ (labels rs).toFinset := by
  induction rs generalizing a b s with
  | nil => simpa [menus,labels] using used
  | cons e more ih =>
    have onTail {t : Finset Nat} {c d : Bool} (listed : t ∈ menus more c d) :
        t ⊆ (labels (e::more)).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr
        (List.mem_append_right _ (List.mem_toFinset.mp (ih listed hx)))
    have onHead {x : Nat} {t : Finset Nat} (upper : x ∈ [e.1,e.2])
        (sub : t ⊆ (labels (e::more)).toFinset) :
        insert x t ⊆ (labels (e::more)).toFinset :=
      Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ upper),sub⟩
    cases a <;> cases b <;>
      simp only [menus,Bool.false_eq_true,ite_false,ite_true,List.append_nil,List.mem_append,
        List.mem_map] at used
    · exact onTail used
    · rcases used with old | ⟨t,ht,rfl⟩
      · exact onTail old
      · exact onHead (by simp) (onTail ht)
    · rcases used with old | ⟨t,ht,rfl⟩
      · exact onTail old
      · exact onHead (by simp) (onTail ht)
    · rcases used with (old | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩
      · exact onTail old
      · exact onHead (by simp) (onTail ht)
      · exact onHead (by simp) (onTail ht)

private theorem best_append {w : Nat → Nat} {xs ys : List (Finset Nat)} {n m : Nat}
    (leftBest : Best w xs n) (rightBest : Best w ys m) : Best w (xs ++ ys) (max n m) := by
  refine ⟨?_,?_⟩
  · rcases Nat.le_total n m with h | h
    · obtain ⟨s,hs,eq⟩ := rightBest.1
      exact ⟨s,List.mem_append_right _ hs,by simpa only [max_eq_right h] using eq⟩
    · obtain ⟨s,hs,eq⟩ := leftBest.1
      exact ⟨s,List.mem_append_left _ hs,by simpa only [max_eq_left h] using eq⟩
  · intro s hs
    rcases List.mem_append.mp hs with first | second
    · exact (leftBest.2 s first).trans (Nat.le_max_left ..)
    · exact (rightBest.2 s second).trans (Nat.le_max_right ..)

private theorem best_insert {w : Nat → Nat} {xs : List (Finset Nat)} {x n : Nat}
    (fresh : ∀ t ∈ xs, x ∉ t) (known : Best w xs n) :
    Best w (xs.map (insert x)) (w x + n) := by
  obtain ⟨s,hs,eq⟩ := known.1
  refine ⟨⟨insert x s,List.mem_map_of_mem hs,?_⟩,?_⟩
  · rw [Finset.sum_insert (fresh s hs),eq]
  · rintro t ht
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp ht
    rw [Finset.sum_insert (fresh old ho)]
    exact Nat.add_le_add_left (known.2 old ho) _

theorem values_best (w : Nat → Nat) {rs : Edges} (simple : (labels rs).Nodup) (a b : Bool) :
    Best w (menus rs a b) (value (values (weigh w rs)) a b) := by
  induction rs generalizing a b with
  | nil => cases a <;> cases b <;> simp [Best,menus,values,weigh,value]
  | cons e rs ih =>
    obtain ⟨_,leftAway,rightAway,distinct⟩ := fresh_head simple
    have fresh {i j : Bool} {x : Nat} (hx : x ∉ labels rs) :
        ∀ t ∈ menus rs i j, x ∉ t := by
      intro t ht used
      exact hx (List.mem_toFinset.mp (menus_subset ht used))
    have l := best_insert (fresh (i := false) (j := b) leftAway) (ih distinct false b)
    have r := best_insert (fresh (i := a) (j := false) rightAway) (ih distinct a false)
    have lr := ih distinct a b
    cases a <;> cases b <;>
      simp only [menus,Bool.false_eq_true,ite_false,ite_true,List.append_nil,values,weigh,List.map_cons,
        List.foldr_cons,update,value,Nat.add_zero] at l r lr ⊢
    · exact lr
    · exact best_append lr r
    · exact best_append lr l
    · simpa only [max_assoc] using best_append (best_append lr l) r

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
