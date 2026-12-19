import ResidualPhaseProductPlanDecision

namespace CanonicalResidual.ProjectionWidth.ProductResolution

open Cslib.Logic.PL
open Unate (clause_failed)
open ProductZone (Counter formula)
open ProductPlan (Table Certified subsetCheck subsetCheck_exact counter_subset)

abbrev Key := ProductPlan.Key

/-- Ordered subclauses of the prefix of length at most the given bound. -/
def faces : Nat → Clause Nat → List (Clause Nat)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | n + 1, l :: tail =>
    let other := faces n tail
    other ++ other.map (l :: ·)

theorem faces_count (n : Nat) (r : Clause Nat) : (faces n r).length ≤ 2 ^ n := by
  induction n generalizing r with
  | zero => simp [faces]
  | succ n ih =>
    cases r with
    | nil => simp [faces]; exact Nat.one_le_pow _ _ (by decide)
    | cons l rest =>
      simp only [faces,List.length_append,List.length_map,pow_succ]
      have h := ih rest
      omega

theorem faces_full {n : Nat} {r : Clause Nat} (h : r.length ≤ n) : r ∈ faces n r := by
  induction n generalizing r with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [empty,faces]
  | succ n ih =>
    cases r with
    | nil => simp [faces]
    | cons l tail =>
      have ht : tail.length ≤ n := Nat.le_of_succ_le_succ h
      exact List.mem_append_right _ (List.mem_map_of_mem (ih ht))

theorem faces_spec {n : Nat} {s r : Clause Nat} (h : r.length ≤ n) :
    s ∈ faces n r ↔ List.Sublist s r := by
  induction n generalizing s r with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [empty,faces]
  | succ n ih =>
    cases r with
    | nil => simp [faces]
    | cons l tail =>
      have ht : tail.length ≤ n := Nat.le_of_succ_le_succ h
      change s ∈ faces n tail ++ (faces n tail).map (l :: ·) ↔ List.Sublist s (l::tail)
      constructor
      · intro hs
        rcases List.mem_append.mp hs with left | right
        · exact (ih ht).mp left |>.cons l
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp right
          exact (ih ht).mp hu |>.cons_cons l
      · intro hs
        cases hs with
        | cons _ rest => exact List.mem_append_left _ ((ih ht).mpr rest)
        | cons_cons _ rest => exact List.mem_append_right _ (List.mem_map_of_mem ((ih ht).mpr rest))

def expand (q : Key) : List Key :=
  if decide (q.2.length ≤ 4) then (faces 4 q.2).map (fun r => (q.1,r)) else [q]

def candidates (qs : List Key) : List Key := (qs.flatMap expand).dedup

theorem in_candidates {qs : List Key} {q : Key} (hq : q ∈ qs) : q ∈ candidates qs := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨q,hq,?_⟩
  unfold expand
  split
  · exact List.mem_map_of_mem (faces_full (of_decide_eq_true ‹_›))
  · simp

theorem expand_count (q : Key) : (expand q).length ≤ 16 := by
  unfold expand
  split
  · rw [List.length_map]
    exact faces_count 4 q.2
  · exact (show (1 : Nat) ≤ 16 by decide)

theorem candidates_count (qs : List Key) : (candidates qs).length ≤ 16 * qs.length := by
  unfold candidates
  apply (List.dedup_sublist _).length_le.trans
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have here := expand_count q
    omega

def subsumes (q p : Key) : Bool := p.1 == q.1 && subsetCheck p.2 q.2

def known (bs : List Key) (q : Key) : Bool := bs.any (subsumes q)

def splits (bs : List Key) (q : Key) : Bool :=
  q.1.1.any fun v => known bs (q.1,(v,false)::q.2) && known bs (q.1,(v,true)::q.2)

def passes (u bs : List Key) : List Key :=
  u.filter (fun q => known bs q || splits bs q)

def seed (u : List Key) (ts : Table) : List Key :=
  u.filter (fun q => ts.any (ProductPlan.coversYes q))

def saturate (u bs : List Key) : List Key := (passes u)^[u.length - bs.length] bs

def closure (u : List Key) (ts : Table) : List Key := saturate u (seed u ts)

def Refutes (q : Key) : Prop := ¬ Counter (formula q.1) q.2

theorem known_sound {bs : List Key} (all : ∀ p ∈ bs, Refutes p) {q : Key}
    (found : known bs q = true) : Refutes q := by
  obtain ⟨p,hp,used⟩ := List.any_eq_true.mp found
  obtain ⟨eq,sub⟩ := Bool.and_eq_true_iff.mp used
  have same : p.1 = q.1 := beq_iff_eq.mp eq
  have inc := (subsetCheck_exact _ _).mp sub
  intro bad
  exact all p hp (counter_subset inc (by simpa only [same] using bad))

theorem split_sound {e : ProductZone.Entry} {r : Clause Nat} (v : Nat)
    (lo : Refutes (e,(v,false)::r)) (hi : Refutes (e,(v,true)::r)) :
    Refutes (e,r) := by
  rintro ⟨a,ha,bad⟩
  cases h : a v with
  | false => exact hi ⟨a,ha,by simp [Clause.eval_cons,Literal.eval,h,bad]⟩
  | true => exact lo ⟨a,ha,by simp [Clause.eval_cons,Literal.eval,h,bad]⟩

theorem passes_sound {u bs : List Key} (all : ∀ p ∈ bs, Refutes p) :
    ∀ q ∈ passes u bs, Refutes q := by
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hq).2 with direct | split
  · exact known_sound all direct
  · unfold splits at split
    obtain ⟨v,_,used⟩ := List.any_eq_true.mp split
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp used
    rcases q with ⟨e,r⟩
    exact split_sound v (known_sound all low) (known_sound all high)

theorem seed_sound {u : List Key} {ts : Table} (ok : Certified ts) : ∀ q ∈ seed u ts, Refutes q := by
  intro q hq
  have found := (List.mem_filter.mp hq).2
  have direct : ProductPlan.reuse ts q = some true := by rw [ProductPlan.reuse,ite_eq_left found]
  exact (ProductPlan.reuse_correct ok direct).mp rfl

theorem iter_sound {u bs : List Key} (ok : ∀ q ∈ bs, Refutes q) (n : Nat) :
    ∀ q ∈ (passes u)^[n] bs, Refutes q := by
  induction n with
  | zero => exact ok
  | succ n ih => rw [Function.iterate_succ_apply']; exact passes_sound ih

theorem closure_sound {u : List Key} {ts : Table} (ok : Certified ts) :
    ∀ q ∈ closure u ts, Refutes q := iter_sound (seed_sound ok) _

theorem passes_subset (u bs : List Key) : passes u bs ⊆ u := fun _ h => (List.mem_filter.mp h).1

theorem known_of_mem {q : Key} {bs : List Key} (used : q ∈ bs) : known bs q = true :=
  List.any_eq_true.mpr ⟨q,used,by simp [subsumes,(subsetCheck_exact _ _).mpr (fun _ h => h)]⟩

theorem passes_extensive {u bs : List Key} (inside : bs ⊆ u) : bs ⊆ passes u bs := by
  intro q hq
  exact List.mem_filter.mpr ⟨inside hq,by simp [known_of_mem hq]⟩

theorem passes_mono (u : List Key) {xs ys : List Key} (sub : xs ⊆ ys) :
    passes u xs ⊆ passes u ys := by
  have transfers {q : Key} (used : known xs q = true) : known ys q = true := by
    obtain ⟨x,hx,hit⟩ := List.any_eq_true.mp used
    exact List.any_eq_true.mpr ⟨x,sub hx,hit⟩
  intro q hq
  obtain ⟨hu,h⟩ := List.mem_filter.mp hq
  apply List.mem_filter.mpr
  refine ⟨hu,Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp h with knownHit | splitHit
  · exact .inl (transfers knownHit)
  · unfold splits at splitHit ⊢
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp splitHit
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp hit
    exact .inr (List.any_eq_true.mpr ⟨v,hv,Bool.and_eq_true_iff.mpr ⟨transfers low,transfers high⟩⟩)

private theorem filter_sublist_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    List.Sublist (xs.filter p) (xs.filter q) := by
  have same : (xs.filter q).filter p = xs.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    cases eq : p x
    · simp
    · simp [h x hx eq]
  rw [← same]
  exact List.filter_sublist

private theorem pass_sublist {u bs : List Key} (ordered : ∃ p, bs = u.filter p) :
    List.Sublist bs (passes u bs) := by
  obtain ⟨p,rfl⟩ := ordered
  apply filter_sublist_of_imp
  intro q hq hp
  have both := passes_extensive (u := u) (bs := u.filter p) (fun _ h => (List.mem_filter.mp h).1)
    (List.mem_filter.mpr ⟨hq,hp⟩)
  exact (List.mem_filter.mp both).2

private theorem stable_after {u bs : List Key} (ordered : ∃ p, bs = u.filter p) (n : Nat)
    (enough : u.length ≤ bs.length + n) :
    passes u ((passes u)^[n] bs) = (passes u)^[n] bs := by
  induction n generalizing bs with
  | zero =>
    change passes u bs = bs
    have bounded : (passes u bs).length ≤ u.length := List.length_filter_le ..
    exact ((pass_sublist ordered).eq_of_length_le (by omega)).symm
  | succ n ih =>
    by_cases same : passes u bs = bs
    · simp [Function.iterate_fixed same,same]
    · have prior := pass_sublist ordered
      have larger : bs.length < (passes u bs).length := by
        by_contra! no
        exact same (prior.eq_of_length_le no).symm
      rw [Function.iterate_succ_apply]
      exact ih ⟨_,rfl⟩ (by omega)

theorem closure_fixed (u : List Key) (ts : Table) :
    passes u (closure u ts) = closure u ts := by
  have budget : u.length ≤ (seed u ts).length + (u.length - (seed u ts).length) := by omega
  exact stable_after (bs := seed u ts) ⟨_,rfl⟩ _ budget

theorem closure_contains_seed (u : List Key) (ts : Table) : seed u ts ⊆ closure u ts := by
  have stage (n : Nat) : ((passes u)^[n] (seed u ts)) ⊆ u := by
    cases n with
    | zero => exact fun _ h => (List.mem_filter.mp h).1
    | succ n => rw [Function.iterate_succ_apply']; exact passes_subset ..
  have includes (n : Nat) : seed u ts ⊆ (passes u)^[n] (seed u ts) := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => passes_extensive (stage n) (ih h)
  exact includes _

theorem closure_least {u after : List Key} {ts : Table} (closed : passes u after = after)
    (extendsSeed : seed u ts ⊆ after) : closure u ts ⊆ after := by
  have reaches (n : Nat) : (passes u)^[n] (seed u ts) ⊆ after := by
    induction n with
    | zero => exact extendsSeed
    | succ n ih => rw [Function.iterate_succ_apply',← closed]; exact passes_mono u ih
  exact reaches _

theorem closure_admits_split {u : List Key} {ts : Table} {q : Key}
    (live : q ∈ u) (ready : splits (closure u ts) q = true) : q ∈ closure u ts := by
  rw [← closure_fixed u ts]
  exact List.mem_filter.mpr ⟨live,by simp [ready]⟩

end CanonicalResidual.ProjectionWidth.ProductResolution

#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.candidates_count
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.split_sound
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.closure_sound
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.closure_fixed
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.closure_least
