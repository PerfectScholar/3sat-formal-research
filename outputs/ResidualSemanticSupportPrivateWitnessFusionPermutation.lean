import ResidualSemanticSupportPrivateWitnessFusionPeakNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation

open Join (Board Factor Satisfiable common remainder relocate trial finish encBoard encFactor)
open Sparse (Pair)
open TwoTerminal (Names)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def sameBoards (xs ys : Board) : Bool :=
  (xs ++ ys).all fun a => xs.count a == ys.count a

theorem same_boards_exact {xs ys : Board} : sameBoards xs ys = true ↔ xs.Perm ys := by
  simp only [sameBoards, List.all_eq_true, beq_iff_eq, List.perm_iff_count]
  refine ⟨?_, fun h a _ => h a⟩
  intro h a
  by_cases seen : a ∈ xs ++ ys
  · exact h a seen
  · rw [List.count_eq_zero_of_not_mem (fun hx => seen (List.mem_append_left _ hx)),
      List.count_eq_zero_of_not_mem (fun hy => seen (List.mem_append_right _ hy))]

def retain (x : Board) (qs : List Board) : List Board :=
  if qs.any (sameBoards x) then qs else x :: qs

def compact (xs : List Board) : List Board := xs.foldr retain []

theorem compact_sublist (xs : List Board) : List.Sublist (compact xs) xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    change List.Sublist (retain x (compact xs)) (x :: xs)
    by_cases found : (compact xs).any (sameBoards x) = true
    · simpa [retain, found] using ih.cons x
    · simpa [retain, found] using ih.cons_cons x

theorem compact_covers {x : Board} {xs : List Board} (seen : x ∈ xs) :
    ∃ y ∈ compact xs, x.Perm y := by
  induction xs with
  | nil => simp at seen
  | cons a xs ih =>
    change ∃ y ∈ retain a (compact xs), x.Perm y
    by_cases found : (compact xs).any (sameBoards a) = true
    · rw [retain, ite_eq_left found]
      rcases List.mem_cons.mp seen with rfl | tail
      · obtain ⟨y, kept, eq⟩ := List.any_eq_true.mp found
        exact ⟨y, kept, same_boards_exact.mp eq⟩
      · exact ih tail
    · rw [retain, ite_eq_right found]
      rcases List.mem_cons.mp seen with rfl | tail
      · exact ⟨x, List.mem_cons_self, List.Perm.refl _⟩
      · obtain ⟨y, kept, eq⟩ := ih tail
        exact ⟨y, List.mem_cons_of_mem _ kept, eq⟩

theorem compact_unique (xs : List Board) :
    (compact xs).Pairwise (fun x y => ¬ x.Perm y) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    change (retain a (compact xs)).Pairwise _
    by_cases found : (compact xs).any (sameBoards a) = true
    · simpa [retain, found] using ih
    · rw [retain, ite_eq_right found]
      exact List.pairwise_cons.mpr ⟨fun y hy eq =>
        found (List.any_eq_true.mpr ⟨y, hy, same_boards_exact.mpr eq⟩), ih⟩

theorem bits_perm {xs ys : Board} (same : xs.Perm ys) : Peak.bits xs = Peak.bits ys := by
  change (encList encFactor xs).length = (encList encFactor ys).length
  induction same with
  | nil => rfl
  | cons a _ ih => simp [encList_cons, ih]
  | swap a b xs =>
    simp only [encList_cons, List.length_append]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem finish_perm {xs ys : Board} (same : xs.Perm ys) : finish xs = finish ys := by
  have empty : xs.any (fun t => t.2.isEmpty) = ys.any (fun t => t.2.isEmpty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨t, h, e⟩ => ⟨t, same.mem_iff.mp h, e⟩,
      fun ⟨t, h, e⟩ => ⟨t, same.mem_iff.mpr h, e⟩⟩
  have dedup : xs.dedup.length = ys.dedup.length := by
    have members (a : Factor) : a ∈ xs.dedup ↔ a ∈ ys.dedup := by
      simpa using same.mem_iff (a := a)
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset (List.nodup_dedup xs) (fun _ h => (members _).mp h))
      (List.Nodup.length_le_of_subset (List.nodup_dedup ys) (fun _ h => (members _).mpr h))
  simp only [finish, empty, dedup]

private theorem common_perm {xs ys : Board} (same : xs.Perm ys) (scope : Names) :
    common scope xs = common scope ys := by
  unfold common
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨t, h, e⟩ => ⟨t, same.mem_iff.mp h, e⟩,
    fun ⟨t, h, e⟩ => ⟨t, same.mem_iff.mpr h, e⟩⟩

private theorem remainder_perm {xs ys : Board} (same : xs.Perm ys) (a : Factor) :
    (remainder xs a).Perm (remainder ys a) :=
  same.filter _

private theorem rest_perm {xs ys : Board} (same : xs.Perm ys) (p : Pair) :
    (Sparse.rest xs p).Perm (Sparse.rest ys p) :=
  remainder_perm (remainder_perm same p.1) p.2

private theorem replace_perm {xs ys : Board} (same : xs.Perm ys) (p : Pair) :
    (Sparse.replace xs p).Perm (Sparse.replace ys p) := by
  unfold Sparse.replace Sparse.boundary
  rw [common_perm (rest_perm same p)]
  exact (rest_perm same p).cons _

private theorem trial_perm {xs ys z : Board} (same : xs.Perm ys) {p : Pair}
    (hit : trial xs p = some z) :
    ∃ w, trial ys p = some w ∧ z.Perm w := by
  have shared := common_perm (remainder_perm same p.1) p.1.1
  unfold trial at hit ⊢
  rw [← shared]
  by_cases eq : (p.1 == p.2) = true
  · simp [eq] at hit
  · by_cases fits : (common p.1.1 (remainder xs p.1)).all p.2.1.contains = true
    · have zEq : relocate xs p.1 p.2 (Join.semijoin (common p.1.1 (remainder xs p.1)) p.1 p.2) = z :=
        by simpa [eq, fits] using hit
      subst z
      refine ⟨relocate ys p.1 p.2 (Join.semijoin (common p.1.1 (remainder xs p.1)) p.1 p.2),
        by simp [eq, fits], ?_⟩
      exact (remainder_perm same p.1).map _
    · simp [eq, fits] at hit

theorem legal_perm {xs ys z : Board} (same : xs.Perm ys) (step : z ∈ Peak.legal xs) :
    ∃ w ∈ Peak.legal ys, z.Perm w := by
  have pair {p : Pair} (listed : p ∈ Join.pairs xs) : p ∈ Join.pairs ys := by
    obtain ⟨l, r⟩ := Join.mem_pairs.mp listed
    exact Join.mem_pairs.mpr ⟨same.mem_iff.mp l, same.mem_iff.mp r⟩
  rcases List.mem_append.mp step with h | h
  · obtain ⟨p, listed, found⟩ := List.mem_flatMap.mp h
    obtain ⟨w, hit, eq⟩ := trial_perm same (Option.mem_toList.mp found)
    refine ⟨w, List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, pair listed, ?_⟩), eq⟩
    exact Option.mem_toList.mpr hit
  · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp h
    obtain ⟨seen, eligible⟩ := List.mem_filter.mp listed
    refine ⟨Sparse.replace ys p, List.mem_append_right _ (List.mem_map.mpr ?_), replace_perm same p⟩
    exact ⟨p, List.mem_filter.mpr ⟨pair seen, eligible⟩, rfl⟩

theorem legal_run_perm {cap : Nat} {xs ys z : Board} (same : xs.Perm ys)
    (path : Peak.LegalRun cap xs z) :
    ∃ w, Peak.LegalRun cap ys w ∧ z.Perm w := by
  induction path generalizing ys with
  | stop fit => exact ⟨ys, .stop (bits_perm same ▸ fit), same⟩
  | go fit step _ ih =>
    obtain ⟨u, h, eq⟩ := legal_perm same step
    obtain ⟨w, rest, out⟩ := ih eq
    exact ⟨w, .go (bits_perm same ▸ fit) h rest, out⟩

def prefixes (ts : Board) : List Peak.Prefix :=
  (compact (Peak.legal ts)).filterMap Peak.extend

def start (ts : Board) : Option Peak.Prefix := Peak.least Peak.price (prefixes ts)

private theorem prefixes_subset (ts : Board) : prefixes ts ⊆ Peak.prefixes ts := by
  intro p hp
  obtain ⟨t, kept, hit⟩ := List.mem_filterMap.mp hp
  exact List.mem_filterMap.mpr ⟨t, List.Sublist.subset (compact_sublist _) kept, hit⟩

private theorem extend_price {xs ys : Board} {p : Peak.Prefix} (same : xs.Perm ys)
    (hit : Peak.extend xs = some p) :
    ∃ q, Peak.extend ys = some q ∧ Peak.price q ≤ Peak.price p := by
  have finishEq := finish_perm same
  have bitsEq := bits_perm same
  by_cases done : (finish xs).isSome = true
  · have out : (xs, xs) = p := by simpa [Peak.extend, done] using hit
    subst p
    refine ⟨(ys, ys), ?_, ?_⟩
    · simp [Peak.extend, ← finishEq, done]
    · simp [Peak.price, bitsEq]
  · obtain ⟨u, next, out⟩ := Option.map_eq_some_iff.mp (by simpa [Peak.extend, done] using hit)
    subst p
    obtain ⟨v, legal, eq⟩ := legal_perm same (Peak.preferred_legal next)
    obtain ⟨q, picked, bound⟩ := Peak.preferred_peak legal
    refine ⟨(ys, q), ?_, ?_⟩
    · simp [Peak.extend, ← finishEq, done, picked]
    · simpa only [Peak.price, bitsEq, bits_perm eq] using bound

private theorem prefixes_cover {ts : Board} {p : Peak.Prefix} (seen : p ∈ Peak.prefixes ts) :
    ∃ q ∈ prefixes ts, Peak.price q ≤ Peak.price p := by
  obtain ⟨x, listed, hit⟩ := List.mem_filterMap.mp seen
  obtain ⟨y, kept, same⟩ := compact_covers listed
  obtain ⟨q, extended, low⟩ := extend_price same hit
  exact ⟨q, List.mem_filterMap.mpr ⟨y, kept, extended⟩, low⟩

theorem minimum_price_preserved (ts : Board) :
    (start ts).map Peak.price = (Peak.start ts).map Peak.price := by
  cases old : Peak.start ts with
  | none =>
    cases new : start ts with
    | none => rfl
    | some q =>
      have seen := prefixes_subset ts (Peak.least_spec new).1
      obtain ⟨p, hit⟩ := Option.isSome_iff_exists.mp
        (Peak.least_total (price := Peak.price) (List.ne_nil_of_mem seen))
      change Peak.start ts = some p at hit
      rw [old] at hit
      contradiction
  | some p =>
    obtain ⟨q, seen, low⟩ := prefixes_cover (Peak.least_spec old).1
    obtain ⟨r, new⟩ := Option.isSome_iff_exists.mp
      (Peak.least_total (price := Peak.price) (List.ne_nil_of_mem seen))
    have upper := ((Peak.least_spec new).2 q seen).trans low
    have lower := (Peak.least_spec old).2 r (prefixes_subset ts (Peak.least_spec new).1)
    change start ts = some r at new
    rw [new]
    exact congrArg some (Nat.le_antisymm upper lower)

theorem prefix_lower_bound {cap : Nat} {ts us : Board} {b : Bool}
    (unsettled : finish ts = none) (path : Peak.LegalRun cap ts us)
    (done : finish us = some b) :
    ∃ p, start ts = some p ∧ Peak.price p ≤ cap := by
  obtain ⟨q, old, low⟩ := Peak.prefix_lower_bound unsettled path done
  have same := minimum_price_preserved ts
  rw [old] at same
  obtain ⟨p, hit, eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨p, hit, eq.symm ▸ low⟩

theorem start_exact {ts : Board} {p : Peak.Prefix} (hit : start ts = some p) :
    Satisfiable p.2 ↔ Satisfiable ts := by
  obtain ⟨t, first, out⟩ := List.mem_filterMap.mp (prefixes_subset ts (Peak.least_spec hit).1)
  by_cases done : (finish t).isSome = true
  · have eq : (t, t) = p := by simpa [Peak.extend, done] using out
    subst p
    exact (Peak.legal_exact first).1
  · obtain ⟨u, next, eq⟩ := Option.map_eq_some_iff.mp (by simpa [Peak.extend, done] using out)
    subst p
    exact (Peak.legal_exact (Peak.preferred_legal next)).1.trans (Peak.legal_exact first).1

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Permutation
