import ResidualNAEQuadraticQuartic

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open scoped BigOperators

set_option maxHeartbeats 1650000

def weightAt (ts : Terms) (s : Support) : Int :=
  ((ts.filter (fun t => t.1 == s)).map Prod.snd).sum

def aggregate (ts : Terms) : Terms :=
  let keys := (ts.map Prod.fst).eraseDups
  (keys.map (fun s => (s,weightAt ts s))).filter (fun t => t.2 != 0)

def pairwiseOnly (ts : Terms) : Bool := ts.all (fun t => decide (t.1.length ≤ 2))

abbrev RationalTerms := List (Support × ℚ)

def rationalValue (a : Nat → Bool) (ts : RationalTerms) : ℚ :=
  (ts.map (fun t => t.2 * monomial a t.1)).sum

theorem value_append (a : Nat → Bool) (xs ys : Terms) :
    value a (xs ++ ys) = value a xs + value a ys := by simp [value]

private theorem weightAt_cons (t : Term) (ts : Terms) (s : Support) :
    (weightAt (t::ts) s : ℚ) = (if s = t.1 then (t.2 : ℚ) else 0) + (weightAt ts s : ℚ) := by
  by_cases h : s = t.1
  · subst s
    simp [weightAt]
  · simp [weightAt,h,Ne.symm h]

private theorem group_over (a : Nat → Bool) (keys : Finset Support) (ts : Terms)
    (covers : ∀ t ∈ ts, t.1 ∈ keys) :
    (∑ s ∈ keys, (weightAt ts s : ℚ) * monomial a s) = value a ts := by
  induction ts with
  | nil => simp [weightAt,value]
  | cons t ts ih =>
    simp only [weightAt_cons,add_mul,Finset.sum_add_distrib,value,List.map_cons,List.sum_cons]
    rw [← value,ih (fun r hr => covers r (List.mem_cons_of_mem _ hr))]
    congr 1
    rw [Finset.sum_eq_single t.1]
    · simp
    · intro k _ ne
      simp [ne]
    · intro no
      exact (no (covers t List.mem_cons_self)).elim

private theorem list_sum_keys (ks : List Support) (nodup : ks.Nodup) (f : Support → ℚ) :
    (ks.map f).sum = ∑ k ∈ ks.toFinset, f k := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using absent),ih rest]

private theorem keep_nonzero (a : Nat → Bool) (ts : Terms) :
    value a (ts.filter fun e => e.2 != 0) = value a ts := by
  induction ts with
  | nil => simp [value]
  | cons e es ih =>
    by_cases h : e.2 = 0 <;> simp [value,h] at ih ⊢ <;> simp [ih]

theorem aggregate_exact (a : Nat → Bool) (ts : Terms) : value a (aggregate ts) = value a ts := by
  rw [aggregate,keep_nonzero]
  simp only [value,List.map_map]
  change (((ts.map Prod.fst).eraseDups).map (fun s => (weightAt ts s : ℚ) * monomial a s)).sum = _
  rw [list_sum_keys _ (List.nodup_eraseDups ..)]
  apply group_over
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem ht))

theorem mem_aggregate {ts : Terms} {t : Term} (ht : t ∈ aggregate ts) :
    (∃ e ∈ ts, e.1 = t.1) ∧ t.2 ≠ 0 := by
  obtain ⟨used,nz⟩ := List.mem_filter.mp ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  exact ⟨List.mem_map.mp (List.mem_eraseDups.mp hs),bne_iff_ne.mp nz⟩

theorem aggregate_keys (ts : Terms) : ((aggregate ts).map Prod.fst).Nodup := by
  have nodup : ((((ts.map Prod.fst).eraseDups).map (fun s => (s,weightAt ts s))).map Prod.fst).Nodup := by
    simpa only [List.map_map,show (Prod.fst ∘ fun s => (s,weightAt ts s)) = id from rfl,List.map_id] using
      (List.nodup_eraseDups (ts.map Prod.fst))
  exact nodup.sublist (List.Sublist.map _ List.filter_sublist)

def delta (v : Nat) (f : (Nat → Bool) → ℚ) (a : Nat → Bool) : ℚ :=
  f (Function.update a v true) - f (Function.update a v false)

def probe : List Nat → ((Nat → Bool) → ℚ) → ℚ
  | [], f => f (fun _ => true)
  | v::vs, f => probe vs (delta v f)

private theorem probe_scale (xs : List Nat) (q : ℚ) (f : (Nat → Bool) → ℚ) :
    probe xs (fun a => q * f a) = q * probe xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simp only [probe]
    rw [show delta v (fun a => q * f a) = fun a => q * delta v f a by
      funext a; simp only [delta]; ring,ih]

private theorem probe_add (xs : List Nat) (f g : (Nat → Bool) → ℚ) :
    probe xs (fun a => f a + g a) = probe xs f + probe xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons v vs ih =>
    simp only [probe]
    rw [show delta v (fun a => f a + g a) = fun a => delta v f a + delta v g a by
      funext a; simp only [delta]; ring,ih]

private theorem probe_zero (xs : List Nat) : probe xs (fun _ => 0) = 0 := by
  have h := probe_scale xs 0 (fun _ => 0)
  simpa only [zero_mul] using h

private def setMonomial (s : Finset Nat) (a : Nat → Bool) : ℚ := ∏ v ∈ s, spin (a v)

private theorem mono_set {s : Support} (h : s.Nodup) (a : Nat → Bool) :
    monomial a s = setMonomial s.toFinset a := by
  induction s with
  | nil => simp [monomial,setMonomial]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    change spin (a x) * monomial a xs = _
    rw [ih tail,List.toFinset_cons]
    have out : x ∉ xs.toFinset := fun h => fresh (List.mem_toFinset.mp h)
    change spin (a x) * (∏ v ∈ xs.toFinset, spin (a v)) = ∏ v ∈ insert x xs.toFinset, spin (a v)
    rw [Finset.prod_insert out]

private theorem setMono_update (a : Nat → Bool) {s : Finset Nat} {v : Nat} (h : v ∉ s) (b : Bool) :
    setMonomial s (Function.update a v b) = setMonomial s a := by
  apply Finset.prod_congr rfl
  intro x hx
  have apart : x ≠ v := by intro eq; subst x; exact h hx
  rw [Function.update_of_ne apart]

private theorem delta_mono (v : Nat) (s : Finset Nat) :
    delta v (setMonomial s) = if v ∈ s then fun a => 2 * setMonomial (s.erase v) a else fun _ => 0 := by
  funext a
  by_cases included : v ∈ s
  · rw [ite_eq_left included,delta]
    have split (b : Bool) : setMonomial s (Function.update a v b) = spin b * setMonomial (s.erase v) a := by
      unfold setMonomial
      rw [← Finset.mul_prod_erase s _ included,Function.update_self]
      congr 1
      exact setMono_update a (Finset.notMem_erase v s) b
    rw [split true,split false]
    simp [spin]
    ring
  · rw [ite_eq_right included,delta,setMono_update a included,setMono_update a included,sub_self]

private theorem probe_set (xs : List Nat) (unique : xs.Nodup) (s : Finset Nat) :
    probe xs (setMonomial s) = if xs.toFinset ⊆ s then (2 : ℚ)^xs.length else 0 := by
  induction xs generalizing s with
  | nil => simp [probe,setMonomial,spin]
  | cons v xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    simp only [probe,delta_mono,List.toFinset_cons,List.length_cons]
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv,probe_scale,ih tail]
      have subset : xs.toFinset ⊆ s.erase v ↔ insert v xs.toFinset ⊆ s := by
        constructor
        · intro hs x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv
          · exact Finset.mem_of_mem_erase (hs hx)
        · intro hs x hx
          exact Finset.mem_erase.mpr ⟨fun e => fresh (e ▸ (List.mem_toFinset.mp hx)),hs (Finset.mem_insert_of_mem hx)⟩
      by_cases incl : insert v xs.toFinset ⊆ s <;> simp [subset,incl,pow_succ,mul_comm]
    · rw [ite_eq_right hv,probe_zero]
      exact (ite_eq_right (fun hs => hv (hs (Finset.mem_insert_self ..)))).symm

private theorem probe_term (q : Support) (unique : q.Nodup) (t : Term) (ht : t.1.Nodup) :
    probe q (fun a => (t.2 : ℚ) * monomial a t.1) =
      (t.2 : ℚ) * (if q.toFinset ⊆ t.1.toFinset then (2 : ℚ)^q.length else 0) := by
  rw [probe_scale,show (fun a => monomial a t.1) = setMonomial t.1.toFinset from funext (mono_set ht),
    probe_set q unique]

private theorem probe_small (q : Support) (unique : q.Nodup) (four : q.length = 4)
    (s : Support) (k : ℚ) (small : s.length ≤ 2) :
    probe q (fun a => k * monomial a s) = 0 := by
  have small_nodup (u : Support) (nodup : u.Nodup) (h : u.length ≤ 2) :
      probe q (fun a => k * monomial a u) = 0 := by
    rw [probe_scale,show (fun a => monomial a u) = setMonomial u.toFinset from funext (mono_set nodup),
      probe_set q unique]
    have impossible : ¬ q.toFinset ⊆ u.toFinset := by
      intro sub
      have card := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup nodup,four] at card
      omega
    simp [impossible]
  obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ := s
  · exact small_nodup [] (by simp) (by simp)
  · exact small_nodup [x] (by simp) (by simp)
  · by_cases eq : x = y
    · subst y
      have cancellation (a : Nat → Bool) : monomial a [x,x] = monomial a [] := by simp [monomial,spin_sq]
      simpa only [cancellation] using (small_nodup [] (by simp) (by simp))
    · exact small_nodup [x,y] (by simpa using eq) (by simp)
  · simp at small

private theorem probe_pairwise (q : Support) (hq : q.Nodup) (four : q.length = 4)
    (ts : RationalTerms) (small : ∀ t ∈ ts, t.1.length ≤ 2) : probe q (fun a => rationalValue a ts) = 0 := by
  induction ts with
  | nil => exact probe_zero q
  | cons t ts ih =>
    change probe q (fun a => t.2 * monomial a t.1 + rationalValue a ts) = 0
    rw [probe_add,probe_small q hq four t.1 t.2 (small _ List.mem_cons_self),
      ih (fun e he => small _ (List.mem_cons_of_mem _ he)),zero_add]

private theorem matching_key {q s : Support} (hq : GoodSupport q) (hs : GoodSupport s) (four : q.length = 4)
    (subset : q.toFinset ⊆ s.toFinset) : q = s := by
  have card := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup hq.2.1,List.toFinset_card_of_nodup hs.2.1,four] at card
  have sized : s.length = 4 := by rcases hs.2.2 with short | same <;> omega
  have sets : q.toFinset = s.toFinset := Finset.eq_of_subset_of_card_le subset (by
    rw [List.toFinset_card_of_nodup hq.2.1,List.toFinset_card_of_nodup hs.2.1,four,sized])
  apply List.Perm.eq_of_pairwise (fun a b _ _ ab ba => Nat.le_antisymm ab ba) hq.1 hs.1
  apply (List.perm_ext_iff_of_nodup hq.2.1 hs.2.1).mpr
  intro v
  rw [← List.mem_toFinset,sets,List.mem_toFinset]

private theorem probe_lookup (q : Support) (hq : GoodSupport q) (four : q.length = 4)
    (ts : Terms) (good : ∀ t ∈ ts, GoodSupport t.1) :
    probe q (fun a => value a ts) = (2 : ℚ)^q.length * (weightAt ts q : ℚ) := by
  induction ts with
  | nil => simp [value,weightAt,probe_zero]
  | cons t ts ih =>
    change probe q (fun a => (t.2 : ℚ) * monomial a t.1 + value a ts) = _
    have ht := good _ List.mem_cons_self
    rw [probe_add,probe_term q hq.2.1 t ht.2.1,ih (fun e he => good _ (List.mem_cons_of_mem _ he)),
      weightAt_cons]
    by_cases matchKey : q = t.1
    · subst q
      simp only [subset_refl,ite_true]
      ring
    · have no : ¬ q.toFinset ⊆ t.1.toFinset := fun sub => matchKey (matching_key hq ht four sub)
      simp [matchKey,no]

private theorem aggregate_weight {ts : Terms} {t : Term} (used : t ∈ aggregate ts) :
    t.2 = weightAt ts t.1 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  rfl

/-- Distinct quartic supports cannot trade their obstruction against each other or pair terms. -/
theorem pairwise_iff_grouped (ts : Terms) (good : ∀ t ∈ ts, GoodSupport t.1) :
    (∃ ps : RationalTerms, (∀ t ∈ ps, t.1.length ≤ 2) ∧ ∀ a, rationalValue a ps = value a ts) ↔
      pairwiseOnly (aggregate ts) = true := by
  constructor
  · rintro ⟨ps,small,same⟩
    rw [pairwiseOnly,List.all_eq_true]
    intro t ht
    rw [decide_eq_true_eq]
    obtain ⟨⟨e,he,eq⟩,nonzero⟩ := mem_aggregate ht
    have gt : GoodSupport t.1 := eq ▸ good e he
    rcases gt.2.2 with short | four
    · exact short
    · have vanish := probe_pairwise t.1 gt.2.1 four ps small
      have function_eq : (fun a => rationalValue a ps) = (fun a => value a ts) := funext same
      rw [function_eq,probe_lookup t.1 gt four ts good,four,← aggregate_weight ht] at vanish
      have productZero : (2 : ℚ)^4 * (t.2 : ℚ) = 0 := vanish
      have killed : (t.2 : ℚ) = 0 := (mul_eq_zero.mp productZero).resolve_left (by norm_num)
      exact (nonzero (by exact_mod_cast killed)).elim
  · intro h
    refine ⟨(aggregate ts).map (fun t => (t.1,(t.2 : ℚ))),?_,?_⟩
    · intro t ht
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
      exact of_decide_eq_true (List.all_eq_true.mp h e he)
    · intro a
      rw [← aggregate_exact a ts]
      simp only [rationalValue,value,List.map_map,Function.comp_def]

#print axioms aggregate_exact
#print axioms aggregate_keys
#print axioms pairwise_iff_grouped

end CanonicalResidual.NAE.QuadraticStar.Batch
