import ResidualPhaseProductResolutionDecision

namespace CanonicalResidual.ProjectionWidth.ProductAlphabet

open Cslib.Logic.PL
open ProductZone (Entry)
open ProductPlan (Table subsetCheck_exact)
open ProductResolution (passes seed closure subsumes)
open ConsequenceClosure (shortWords mem_shortWords)

abbrev Key := ProductResolution.Key

def entries (qs : List Key) : List Entry := (qs.map Prod.fst).dedup

def offered (qs : List Key) (e : Entry) : List Key := qs.filter (fun q => q.1 == e)

def alphabet (qs : List Key) (e : Entry) : Clause Nat := ((offered qs e).flatMap Prod.snd).dedup

def words (qs : List Key) (e : Entry) : List Key :=
  (shortWords (alphabet qs e) 4).map (fun r => (e,r))

def overflow (qs : List Key) : List Key := qs.filter (fun q => decide (4 < q.2.length))

def extend (qs : List Key) : List Key := (overflow qs ++ (entries qs).flatMap (words qs)).dedup

theorem mem_entries {qs : List Key} {e : Entry} : e ∈ entries qs ↔ ∃ q ∈ qs, q.1 = e := by
  simp only [entries,List.mem_dedup,List.mem_map]

theorem mem_alphabet {qs : List Key} {e : Entry} {l : Literal Nat} :
    l ∈ alphabet qs e ↔ ∃ q ∈ qs, q.1 = e ∧ l ∈ q.2 := by
  simp only [alphabet,offered,List.mem_dedup,List.mem_flatMap,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨q,⟨hq,h⟩,hl⟩ => ⟨q,hq,h,hl⟩,fun ⟨q,hq,h,hl⟩ => ⟨q,⟨hq,h⟩,hl⟩⟩

theorem mem_words {qs : List Key} {e : Entry} {r : Clause Nat} :
    (e,r) ∈ words qs e ↔ r.length ≤ 4 ∧ r ⊆ alphabet qs e := by
  simp only [words,List.mem_map,Prod.mk.injEq,true_and,exists_eq_right,mem_shortWords]

theorem in_extend {qs : List Key} {e : Entry} {r : Clause Nat}
    (present : e ∈ entries qs) (size : r.length ≤ 4) (scope : r ⊆ alphabet qs e) :
    (e,r) ∈ extend qs :=
  List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,present,mem_words.mpr ⟨size,scope⟩⟩))

theorem contains_old (qs : List Key) : ProductResolution.candidates qs ⊆ extend qs := by
  intro p hp
  obtain ⟨q,hq,on⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hp)
  have live : q.1 ∈ entries qs := mem_entries.mpr ⟨q,hq,rfl⟩
  have scope : q.2 ⊆ alphabet qs q.1 := fun l hl => mem_alphabet.mpr ⟨q,hq,rfl,hl⟩
  unfold ProductResolution.expand at on
  split at on
  · rename_i small
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp on
    have width : q.2.length ≤ 4 := of_decide_eq_true small
    have left := (ProductResolution.faces_spec width).mp hr
    exact in_extend live (left.length_le.trans width) (fun _ h => scope (left.subset h))
  · rename_i large
    have equal : p = q := List.mem_singleton.mp on
    subst p
    have wide : 4 < q.2.length := Nat.lt_of_not_ge (fun h => large (decide_eq_true h))
    exact List.mem_dedup.mpr (List.mem_append_left _
      (List.mem_filter.mpr ⟨hq,decide_eq_true wide⟩))

theorem extend_count (qs : List Key) :
    (extend qs).length ≤ (overflow qs).length +
      ((entries qs).map (fun e => (shortWords (alphabet qs e) 4).length)).sum := by
  unfold extend
  apply (List.dedup_sublist _).length_le.trans
  simp only [List.length_append,List.length_flatMap,words,List.length_map]
  rfl

theorem overflow_eq_nil {qs : List Key} (wide : ∀ q ∈ qs, q.2.length ≤ 4) : overflow qs = [] := by
  unfold overflow
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp [Nat.not_lt_of_ge (wide q hq)]

theorem no_new_seed {u : List Key} {ts : Table} (h : seed u ts = []) :
    closure u ts = [] := by
  have no : passes u [] = [] := by simp [passes,ProductResolution.known,ProductResolution.splits]
  rw [ProductResolution.closure,h,ProductResolution.saturate,Function.iterate_fixed no]

theorem closure_enlarge {u v : List Key} (more : u ⊆ v) (ts : Table) :
    closure u ts ⊆ closure v ts := by
  have seedLE : seed u ts ⊆ seed v ts := by
    intro q hq
    obtain ⟨live,yes⟩ := List.mem_filter.mp hq
    exact List.mem_filter.mpr ⟨more live,yes⟩
  have passLE (xs : List Key) : passes u xs ⊆ passes v xs := by
    intro q hit
    obtain ⟨live,yes⟩ := List.mem_filter.mp hit
    exact List.mem_filter.mpr ⟨more live,yes⟩
  have reaches (n : Nat) : (passes u)^[n] (seed u ts) ⊆ closure v ts := by
    induction n with
    | zero => exact fun _ h => ProductResolution.closure_contains_seed _ _ (seedLE h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro q hit
      have next := ProductResolution.passes_mono v ih (passLE _ hit)
      rw [ProductResolution.closure_fixed] at next
      exact next
  exact reaches _

/-- The finite rule system includes every ordinary resolvent that fits the
    candidate pool, with weakening permitted on each parent. -/
inductive Derives (u : List Key) (ts : Table) : Key → Prop
  | initial {q : Key} : q ∈ seed u ts → Derives u ts q
  | weaken {p q : Key} : q ∈ u → subsumes q p = true → Derives u ts p → Derives u ts q
  | resolve {e : Entry} {r : Clause Nat} {v : Nat} {p₀ p₁ : Key} :
      (e,r) ∈ u → v ∈ e.1 →
      subsumes (e,(v,false)::r) p₀ = true → subsumes (e,(v,true)::r) p₁ = true →
      Derives u ts p₀ → Derives u ts p₁ → Derives u ts (e,r)

theorem follows_weaken {u : List Key} {ts : Table} {q p : Key} (live : q ∈ u)
    (rel : subsumes q p = true) (learned : p ∈ closure u ts) : q ∈ closure u ts := by
  have hit : ProductResolution.known (closure u ts) q = true := List.any_eq_true.mpr ⟨p,learned,rel⟩
  rw [← ProductResolution.closure_fixed u ts]
  exact List.mem_filter.mpr ⟨live,by simp [hit]⟩

theorem follows_resolve {u : List Key} {ts : Table} {e : Entry} {r : Clause Nat}
    {v : Nat} {p₀ p₁ : Key} (live : (e,r) ∈ u) (pivot : v ∈ e.1)
    (a : subsumes (e,(v,false)::r) p₀ = true) (b : subsumes (e,(v,true)::r) p₁ = true)
    (p : p₀ ∈ closure u ts) (q : p₁ ∈ closure u ts) : (e,r) ∈ closure u ts := by
  apply ProductResolution.closure_admits_split live
  exact List.any_eq_true.mpr ⟨v,pivot,Bool.and_eq_true_iff.mpr
    ⟨List.any_eq_true.mpr ⟨p₀,p,a⟩,List.any_eq_true.mpr ⟨p₁,q,b⟩⟩⟩

theorem closure_iff_derives {u : List Key} {ts : Table} {q : Key} :
    q ∈ closure u ts ↔ Derives u ts q := by
  constructor
  · have all (n : Nat) : ∀ k ∈ (passes u)^[n] (seed u ts), Derives u ts k := by
      induction n with
      | zero => exact fun _ h => Derives.initial h
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        intro k hk
        obtain ⟨here,hit⟩ := List.mem_filter.mp hk
        rcases Bool.or_eq_true_iff.mp hit with direct | split
        · obtain ⟨p,hp,rel⟩ := List.any_eq_true.mp direct
          exact Derives.weaken here rel (ih p hp)
        · rcases k with ⟨e,r⟩
          obtain ⟨v,hv,rel⟩ := List.any_eq_true.mp (show e.1.any _ = true from split)
          obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp rel
          obtain ⟨p,hp,a⟩ := List.any_eq_true.mp low
          obtain ⟨q,hq,b⟩ := List.any_eq_true.mp high
          exact Derives.resolve here hv a b (ih p hp) (ih q hq)
    exact all _ q
  · intro h
    induction h with
    | initial hit => exact ProductResolution.closure_contains_seed _ _ hit
    | weaken here rel _ done => exact follows_weaken here rel done
    | resolve here pivot a b _ _ first second => exact follows_resolve here pivot a b first second

theorem learned_with_observed_letters {qs : List Key} {ts : Table} {e : Entry} {r : Clause Nat}
    {v : Nat} {p₀ p₁ : Key} (present : e ∈ entries qs) (width : r.length ≤ 4)
    (scope : r ⊆ alphabet qs e) (pivot : v ∈ e.1)
    (a : subsumes (e,(v,false)::r) p₀ = true) (b : subsumes (e,(v,true)::r) p₁ = true)
    (p : p₀ ∈ closure (extend qs) ts) (q : p₁ ∈ closure (extend qs) ts) :
    (e,r) ∈ closure (extend qs) ts := follows_resolve (in_extend present width scope) pivot a b p q

private theorem holds_of_subsumes (a : Entry → Nat → Bool) {p q : Key}
    (h : subsumes q p = true) (hp : p.2.eval (a p.1) = true) :
    q.2.eval (a q.1) = true := by
  obtain ⟨same,inc⟩ := Bool.and_eq_true_iff.mp h
  have eq : p.1 = q.1 := beq_iff_eq.mp same
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have before : p.2.eval (a q.1) = false := Unate.clause_failed.mpr
    (fun l hl => Unate.clause_failed.mp bad l ((subsetCheck_exact _ _).mp inc hl))
  exact Bool.false_ne_true (before.symm.trans (by simpa only [eq] using hp))

theorem learned_from_evidence {u : List Key} {ts : Table} (a : Entry → Nat → Bool)
    (initial : ∀ q, (q,some true) ∈ ts → q.2.eval (a q.1) = true) :
    ∀ q ∈ closure u ts, q.2.eval (a q.1) = true := by
  intro q hq
  have proof := closure_iff_derives.mp hq
  clear hq
  induction proof with
  | initial h =>
    obtain ⟨⟨p,b⟩,hp,found⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    simp only [ProductPlan.coversYes,Bool.and_eq_true,beq_iff_eq] at found
    obtain ⟨⟨entry,rfl⟩,inc⟩ := found
    exact holds_of_subsumes a (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr entry,inc⟩) (initial _ hp)
  | weaken _ rel _ ih => exact holds_of_subsumes a rel ih
  | @resolve e r v p₀ p₁ _ _ lo hi _ _ ih₀ ih₁ =>
    have left := holds_of_subsumes a lo ih₀
    have right := holds_of_subsumes a hi ih₁
    apply Bool.eq_true_of_not_eq_false
    intro bad
    cases hv : a e v
    · simp [Clause.eval_cons,Literal.eval,hv,bad] at right
    · simp [Clause.eval_cons,Literal.eval,hv,bad] at left

end CanonicalResidual.ProjectionWidth.ProductAlphabet

#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.contains_old
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.extend_count
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.closure_enlarge
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.closure_iff_derives
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.no_new_seed
#print axioms CanonicalResidual.ProjectionWidth.ProductAlphabet.learned_from_evidence
