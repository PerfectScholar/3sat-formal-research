import ResidualSemanticSupportPrivateWitnessFusionPermutationCommute

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch

open Join (Board Factor Satisfiable encFactor)
open Sparse (Pair)
open Turing.MultiTapeTM

set_option maxHeartbeats 1800000
set_option maxRecDepth 18500

def Apart (p q : Pair) : Prop :=
  q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2

def ScopeOK (ts : Board) (p q : Pair) : Prop :=
  Sparse.boundary ts p ≠ q.1.1 ∧ Sparse.boundary ts p ≠ q.2.1

def compatible (ts : Board) (p q : Pair) : Prop :=
  Apart p q ∧ ScopeOK ts p q ∧ ScopeOK ts q p

theorem compatible_symm {ts : Board} {p q : Pair} (h : compatible ts p q) :
    compatible ts q p := by
  obtain ⟨⟨a, b, c, d⟩, pq, qp⟩ := h
  exact ⟨⟨Ne.symm a, Ne.symm c, Ne.symm b, Ne.symm d⟩, qp, pq⟩

def summary (ts : Board) (p : Pair) : Factor := Sparse.fuse (Sparse.boundary ts p) p

private theorem summary_ne {ts : Board} {p q : Pair} (safe : ScopeOK ts p q) :
    summary ts p ≠ q.1 ∧ summary ts p ≠ q.2 :=
  ⟨fun e => safe.1 (congrArg Prod.fst e), fun e => safe.2 (congrArg Prod.fst e)⟩

private theorem rebuilt_rest {ts : Board} {p q : Pair} (safe : ScopeOK ts p q) :
    Sparse.rest (Sparse.replace ts p) q = summary ts p :: Sparse.rest (Sparse.rest ts p) q := by
  obtain ⟨neL, neR⟩ := summary_ne safe
  change Sparse.rest (summary ts p :: Sparse.rest ts p) q = _
  simp [Sparse.rest, Join.remainder, neL, neR]

theorem boundary_stable {ts : Board} {p q : Pair}
    (apart : Apart p q) (safe : ScopeOK ts p q) (pl : p.1 ∈ ts) (pr : p.2 ∈ ts)
    (l : q.1 ∈ ts) (r : q.2 ∈ ts) :
    Sparse.boundary (Sparse.replace ts p) q = Sparse.boundary ts q := by
  unfold Sparse.boundary Join.common
  rw [rebuilt_rest safe]
  apply List.filter_congr
  intro v inQ
  have onQ : v ∈ q.1.1 ∨ v ∈ q.2.1 := by simpa using inQ
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨t, ht, on⟩
    rcases List.mem_cons.mp ht with rfl | tail
    · rcases (Sparse.mem_boundary.mp on).1 with left | right
      · exact ⟨p.1, Sparse.mem_rest.mpr ⟨pl, Ne.symm apart.1, Ne.symm apart.2.2.1⟩, left⟩
      · exact ⟨p.2, Sparse.mem_rest.mpr ⟨pr, Ne.symm apart.2.1, Ne.symm apart.2.2.2⟩, right⟩
    · obtain ⟨base, offL, offR⟩ := Sparse.mem_rest.mp tail
      exact ⟨t, Sparse.mem_rest.mpr ⟨(Sparse.mem_rest.mp base).1, offL, offR⟩, on⟩
  · rintro ⟨t, ht, on⟩
    obtain ⟨base, offL, offR⟩ := Sparse.mem_rest.mp ht
    by_cases removed : t = p.1 ∨ t = p.2
    · have inPair : v ∈ p.1.1 ∨ v ∈ p.2.1 := by
        rcases removed with e | e
        · exact Or.inl (e ▸ on)
        · exact Or.inr (e ▸ on)
      have liveOutside : ∃ f ∈ Sparse.rest ts p, v ∈ f.1 := by
        rcases onQ with left | right
        · exact ⟨q.1, Sparse.mem_rest.mpr ⟨l, apart.1, apart.2.1⟩, left⟩
        · exact ⟨q.2, Sparse.mem_rest.mpr ⟨r, apart.2.2.1, apart.2.2.2⟩, right⟩
      exact ⟨summary ts p, List.mem_cons_self, Sparse.mem_boundary.mpr ⟨inPair, liveOutside⟩⟩
    · have keep : t ∈ Sparse.rest (Sparse.rest ts p) q :=
        Sparse.mem_rest.mpr ⟨Sparse.mem_rest.mpr
          ⟨base, fun h => removed (Or.inl h), fun h => removed (Or.inr h)⟩, offL, offR⟩
      exact ⟨t, List.mem_cons_of_mem _ keep, on⟩

private theorem both_rest_same (ts : Board) (p q : Pair) :
    Sparse.rest (Sparse.rest ts p) q = Sparse.rest (Sparse.rest ts q) p := by
  simp only [Sparse.rest, Join.remainder, List.filter_filter]
  apply List.filter_congr
  intro t _
  simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

theorem compatible_fusions_commute {ts : Board} {p q : Pair}
    (good : compatible ts p q) (pl : p.1 ∈ ts) (pr : p.2 ∈ ts) (ql : q.1 ∈ ts) (qr : q.2 ∈ ts) :
    (Sparse.replace (Sparse.replace ts p) q).Perm (Sparse.replace (Sparse.replace ts q) p) := by
  change (summary (Sparse.replace ts p) q :: Sparse.rest (Sparse.replace ts p) q).Perm
    (summary (Sparse.replace ts q) p :: Sparse.rest (Sparse.replace ts q) p)
  rw [rebuilt_rest good.2.1, rebuilt_rest good.2.2, both_rest_same]
  simp only [summary, boundary_stable good.1 good.2.1 pl pr ql qr,
    boundary_stable (compatible_symm good).1 good.2.2 ql qr pl pr]
  exact List.Perm.swap _ _ _

def weight (t : Factor) : Nat := 2 * (encFactor t).length + 1

theorem bits_cons (t : Factor) (ts : Board) : Peak.bits (t :: ts) = Peak.bits ts + weight t := by
  change (encList encFactor (t :: ts)).length = (encList encFactor ts).length + _
  simp only [encList_cons, List.length_append, length_frame, weight]
  omega

private theorem count_remainder {a b : Factor} (different : a ≠ b) (ts : Board) :
    (Join.remainder ts b).count a = ts.count a := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    by_cases bHit : x = b
    · subst x
      simpa [Join.remainder, Ne.symm different] using ih
    · have kept : Join.remainder (x :: xs) b = x :: Join.remainder xs b :=
        by simp [Join.remainder, bHit]
      rw [kept, List.count_cons, List.count_cons, ih]

private theorem remainder_bits (t : Factor) (ts : Board) :
    Peak.bits (Join.remainder ts t) + ts.count t * weight t = Peak.bits ts := by
  induction ts with
  | nil => simp [Join.remainder]
  | cons x xs ih =>
    by_cases hit : x = t
    · subst x
      have dropped : Join.remainder (t :: xs) t = Join.remainder xs t :=
        by simp [Join.remainder]
      rw [dropped, List.count_cons_self, Nat.add_mul, Nat.one_mul, bits_cons]
      omega
    · have kept : Join.remainder (x :: xs) t = x :: Join.remainder xs t :=
        by simp [Join.remainder, hit]
      rw [kept, List.count_cons_of_ne hit, bits_cons, bits_cons]
      omega

theorem rest_bits_le (ts : Board) (p : Pair) : Peak.bits (Sparse.rest ts p) ≤ Peak.bits ts := by
  have left := remainder_bits p.1 ts
  have right := remainder_bits p.2 (Join.remainder ts p.1)
  unfold Sparse.rest
  omega

def removedCost (ts : Board) (p : Pair) : Nat :=
  ts.count p.1 * weight p.1 + ts.count p.2 * weight p.2

theorem rest_bits {ts : Board} {p : Pair} (different : p.1 ≠ p.2) :
    Peak.bits (Sparse.rest ts p) + removedCost ts p = Peak.bits ts := by
  have left := remainder_bits p.1 ts
  have right := remainder_bits p.2 (Join.remainder ts p.1)
  rw [count_remainder (Ne.symm different)] at right
  unfold Sparse.rest removedCost
  omega

def delta (ts : Board) (p : Pair) : Int := (weight (summary ts p) : Int) - removedCost ts p

theorem step_bits {ts : Board} {p : Pair} (different : p.1 ≠ p.2) :
    (Peak.bits (Sparse.replace ts p) : Int) = (Peak.bits ts : Int) + delta ts p := by
  have rest := rest_bits (ts := ts) different
  change (Peak.bits (summary ts p :: Sparse.rest ts p) : Int) = _
  rw [bits_cons, delta]
  omega

def Resident (root ts : Board) (p : Pair) : Prop :=
  p.1 ∈ ts ∧ p.2 ∈ ts ∧ Peak.eligible p = true ∧
    Sparse.boundary ts p = Sparse.boundary root p ∧ ts.count p.1 = root.count p.1 ∧
      ts.count p.2 = root.count p.2

theorem resident_delta {root ts : Board} {p : Pair} (live : Resident root ts p) :
    delta ts p = delta root p := by
  obtain ⟨_, _, _, boundary, l, r⟩ := live
  simp only [delta, summary, removedCost, boundary, l, r]

private theorem eligible_ne {p : Pair} (h : Peak.eligible p = true) : p.1 ≠ p.2 := by
  simp only [Peak.eligible, Bool.and_eq_true] at h
  simpa using h.1

theorem resident_legal {root ts : Board} {p : Pair} (live : Resident root ts p) :
    Sparse.replace ts p ∈ Peak.legal ts :=
  List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr
    ⟨Join.mem_pairs.mpr ⟨live.1, live.2.1⟩, live.2.2.1⟩, rfl⟩)

theorem resident_after {root ts : Board} {p q : Pair} (good : compatible root p q)
    (liveP : Resident root ts p) (liveQ : Resident root ts q) :
    Resident root (Sparse.replace ts p) q := by
  obtain ⟨apart, safe0, _⟩ := good
  obtain ⟨pl, pr, _, frontP, _, _⟩ := liveP
  obtain ⟨ql, qr, eligible, frontQ, countL, countR⟩ := liveQ
  have safe : ScopeOK ts p q := by simpa only [ScopeOK, frontP] using safe0
  obtain ⟨noL, noR⟩ := summary_ne safe
  have counts {t : Factor} (no : summary ts p ≠ t) (a : t ≠ p.1) (b : t ≠ p.2) :
      (Sparse.replace ts p).count t = ts.count t := by
    change (summary ts p :: Sparse.rest ts p).count t = _
    rw [List.count_cons_of_ne no]
    exact (count_remainder b _).trans (count_remainder a _)
  exact ⟨List.mem_cons_of_mem _ (Sparse.mem_rest.mpr ⟨ql, apart.1, apart.2.1⟩),
    List.mem_cons_of_mem _ (Sparse.mem_rest.mpr ⟨qr, apart.2.2.1, apart.2.2.2⟩),
    eligible, (boundary_stable apart safe pl pr ql qr).trans frontQ,
    (counts noL apart.1 apart.2.1).trans countL, (counts noR apart.2.2.1 apart.2.2.2).trans countR⟩

def run (ts : Board) (ps : List Pair) : Board := ps.foldl Sparse.replace ts

def prefixes (ts : Board) : List Pair → List Board
  | [] => [ts]
  | p :: rest => ts :: prefixes (Sparse.replace ts p) rest

private theorem resident_tail {root ts : Board} {p : Pair} {ps : List Pair}
    (compatiblePairs : (p :: ps).Pairwise (compatible root))
    (live : ∀ q ∈ p :: ps, Resident root ts q) :
    ∀ q ∈ ps, Resident root (Sparse.replace ts p) q := by
  intro q h
  exact resident_after ((List.pairwise_cons.mp compatiblePairs).1 q h)
    (live p List.mem_cons_self) (live q (List.mem_cons_of_mem _ h))

theorem run_exact {root ts : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p) :
    Satisfiable (run ts ps) ↔ Satisfiable ts := by
  induction ps generalizing ts with
  | nil => rfl
  | cons p ps ih =>
    exact (ih good.tail (resident_tail good live)).trans
      (Peak.legal_exact (resident_legal (live p List.mem_cons_self))).1

theorem run_bits {root ts : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p) :
    (Peak.bits (run ts ps) : Int) = (Peak.bits ts : Int) + (ps.map (delta root)).sum := by
  induction ps generalizing ts with
  | nil => simp [run]
  | cons p ps ih =>
    have first := live p List.mem_cons_self
    change (Peak.bits (run (Sparse.replace ts p) ps) : Int) =
      (Peak.bits ts : Int) + ((p :: ps).map (delta root)).sum
    rw [ih good.tail (resident_tail good live), step_bits (eligible_ne first.2.2.1), resident_delta first]
    simp only [List.map_cons, List.sum_cons]
    omega

def untouched (ps : List Pair) (f : Factor) : Bool :=
  ps.all fun p => (!(f == p.1)) && (!(f == p.2))

private theorem rest_filter (ts : Board) (ps : List Pair) (p : Pair) :
    (Sparse.rest ts p).filter (untouched ps) = ts.filter (untouched (p :: ps)) := by
  simp only [Sparse.rest, Join.remainder, List.filter_filter]
  apply List.filter_congr
  intro t _
  simp only [untouched, List.all_cons, Bool.and_assoc, Bool.and_comm]

theorem run_decompose {root ts : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p) :
    run ts ps = (ps.map (summary root)).reverse ++ ts.filter (untouched ps) := by
  induction ps generalizing ts with
  | nil =>
    change ts = ts.filter (fun _ => true)
    simp
  | cons p ps ih =>
    have first := live p List.mem_cons_self
    have front := first.2.2.2.1
    have keep : untouched ps (summary root p) = true := by
      unfold untouched
      apply List.all_eq_true.mpr
      intro q listed
      obtain ⟨noL, noR⟩ := summary_ne ((List.pairwise_cons.mp good).1 q listed).2.1
      simp [noL, noR]
    change run (Sparse.replace ts p) ps = _
    rw [ih good.tail (resident_tail good live)]
    have form : Sparse.replace ts p = summary root p :: Sparse.rest ts p := by
      simp only [Sparse.replace, summary, front]
    rw [form, List.filter_cons, ite_eq_left keep, rest_filter]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem run_perm {root ts : Board} {ps qs : List Pair} (good : ps.Pairwise (compatible root))
    (live : ∀ p ∈ ps, Resident root ts p) (same : ps.Perm qs) :
    (run ts ps).Perm (run ts qs) := by
  have ready : ∀ p ∈ qs, Resident root ts p := fun p h => live p (same.mem_iff.mpr h)
  have goodQ := same.pairwise_iff (fun h => compatible_symm h) |>.mp good
  rw [run_decompose good live, run_decompose goodQ ready]
  have rest : ts.filter (untouched ps) = ts.filter (untouched qs) := by
    apply List.filter_congr
    intro f _
    apply Bool.eq_iff_iff.mpr
    simp only [untouched, List.all_eq_true]
    exact ⟨fun h p mp => h p (same.mem_iff.mpr mp), fun h p mp => h p (same.mem_iff.mp mp)⟩
  rw [rest]
  exact ((List.reverse_perm _).trans
    ((same.map (summary root)).trans (List.reverse_perm _).symm)).append_right _

def ordered (root : Board) (ps : List Pair) : List Pair :=
  (ps.filter fun p => decide (delta root p ≤ 0)) ++ (ps.filter fun p => decide (0 < delta root p))

theorem ordered_perm (root : Board) (ps : List Pair) : (ordered root ps).Perm ps := by
  have complement : (fun p => decide (0 < delta root p)) = (fun p => !decide (delta root p ≤ 0)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp
  unfold ordered
  rw [complement]
  exact List.filter_append_perm _ ps

private theorem root_ordered {root : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root root p) :
    (ordered root ps).Pairwise (compatible root) ∧ ∀ p ∈ ordered root ps, Resident root root p :=
  ⟨(ordered_perm root ps).symm.pairwise_iff (fun h => compatible_symm h) |>.mp good,
    fun p h => live p ((ordered_perm root ps).mem_iff.mp h)⟩

private theorem nonincreasing_prefixes {root ts : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p)
    (small : ∀ p ∈ ps, delta root p ≤ 0) :
    ∀ b ∈ prefixes ts ps, Peak.bits b ≤ Peak.bits ts := by
  induction ps generalizing ts with
  | nil => simp [prefixes]
  | cons p ps ih =>
    intro b h
    rw [prefixes] at h
    rcases List.mem_cons.mp h with rfl | tail
    · rfl
    · have first := live p List.mem_cons_self
      have step := step_bits (ts := ts) (eligible_ne first.2.2.1)
      rw [resident_delta first] at step
      have cut := small p List.mem_cons_self
      have bound := ih good.tail (resident_tail good live)
        (fun q hq => small q (List.mem_cons_of_mem _ hq)) b tail
      omega

private theorem initial_mem_prefixes (ts : Board) (ps : List Pair) : ts ∈ prefixes ts ps := by
  cases ps <;> simp [prefixes]

private theorem nondecreasing_prefixes {root ts : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p)
    (large : ∀ p ∈ ps, 0 ≤ delta root p) :
    ∀ b ∈ prefixes ts ps, Peak.bits b ≤ Peak.bits (run ts ps) := by
  induction ps generalizing ts with
  | nil => simp [prefixes, run]
  | cons p ps ih =>
    intro b h
    rw [prefixes] at h
    have next := ih good.tail (resident_tail good live)
      (fun q hq => large q (List.mem_cons_of_mem _ hq))
    change Peak.bits b ≤ Peak.bits (run (Sparse.replace ts p) ps)
    rcases List.mem_cons.mp h with rfl | tail
    · have first := live p List.mem_cons_self
      have step := step_bits (ts := b) (eligible_ne first.2.2.1)
      rw [resident_delta first] at step
      have grows := large p List.mem_cons_self
      exact (by omega : Peak.bits b ≤ Peak.bits (Sparse.replace b p)).trans
        (next _ (initial_mem_prefixes _ _))
    · exact next b tail

private theorem split_prefixes {ts b : Board} {as bs : List Pair} (seen : b ∈ prefixes ts (as ++ bs)) :
    b ∈ prefixes ts as ∨ b ∈ prefixes (run ts as) bs := by
  induction as generalizing ts with
  | nil => exact Or.inr seen
  | cons p as ih =>
    simp only [List.cons_append, prefixes] at seen
    rcases List.mem_cons.mp seen with rfl | tail
    · exact Or.inl (initial_mem_prefixes _ _)
    · rcases ih tail with left | right
      · rw [prefixes]
        exact Or.inl (List.mem_cons_of_mem _ left)
      · exact Or.inr right

private theorem resident_after_run {root ts : Board} {as bs : List Pair}
    (good : (as ++ bs).Pairwise (compatible root))
    (live : ∀ p ∈ as ++ bs, Resident root ts p) :
    ∀ p ∈ bs, Resident root (run ts as) p := by
  induction as generalizing ts with
  | nil => exact live
  | cons p rest ih => exact ih good.tail (resident_tail good live)

theorem final_mem_prefixes (ts : Board) (ps : List Pair) : run ts ps ∈ prefixes ts ps := by
  induction ps generalizing ts with
  | nil => exact initial_mem_prefixes ts []
  | cons p ps ih =>
    rw [prefixes]
    exact List.mem_cons_of_mem _ (ih (Sparse.replace ts p))

theorem ordered_peak {root : Board} {ps : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root root p) :
    ∀ b ∈ prefixes root (ordered root ps),
      Peak.bits b ≤ max (Peak.bits root) (Peak.bits (run root (ordered root ps))) := by
  obtain ⟨grouped, resident⟩ := root_ordered good live
  intro b seen
  let as := ps.filter fun p => decide (delta root p ≤ 0)
  let bs := ps.filter fun p => decide (0 < delta root p)
  change (as ++ bs).Pairwise (compatible root) at grouped
  change b ∈ prefixes root (as ++ bs) at seen
  have apart := List.pairwise_append.mp grouped
  have small : ∀ p ∈ as, delta root p ≤ 0 := by
    intro p h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have large : ∀ p ∈ bs, 0 ≤ delta root p := by
    intro p h
    exact le_of_lt (of_decide_eq_true (List.mem_filter.mp h).2)
  rcases split_prefixes seen with first | second
  · exact (nonincreasing_prefixes apart.1 (fun p h => resident p (List.mem_append_left _ h)) small _ first).trans
      (Nat.le_max_left ..)
  · have upper := nondecreasing_prefixes apart.2.1 (resident_after_run grouped resident) large _ second
    have eq : run root (ordered root ps) = run (run root as) bs := by
      exact List.foldl_append
    exact (eq ▸ upper).trans (Nat.le_max_right ..)

theorem optimal_peak {root : Board} {ps qs : List Pair}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root root p)
    (same : ps.Perm qs) {cap : Nat} (fits : ∀ b ∈ prefixes root qs, Peak.bits b ≤ cap) :
    ∀ b ∈ prefixes root (ordered root ps), Peak.bits b ≤ cap := by
  have lastEqual := Permutation.bits_perm
    ((run_perm good live (ordered_perm root ps).symm).symm.trans (run_perm good live same))
  intro b hb
  exact (ordered_peak good live _ hb).trans (max_le (fits _ (initial_mem_prefixes _ _))
    (lastEqual ▸ fits _ (final_mem_prefixes _ _)))

private theorem path_prepend {root ts out : Board} {ps : List Pair} {cap : Nat}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root ts p)
    (fits : ∀ b ∈ prefixes ts ps, Peak.bits b ≤ cap)
    (suffix : Peak.LegalRun cap (run ts ps) out) : Peak.LegalRun cap ts out := by
  induction ps generalizing ts with
  | nil => exact suffix
  | cons p ps ih =>
    refine .go (fits _ (initial_mem_prefixes _ _)) (resident_legal (live p List.mem_cons_self))
      (ih good.tail (resident_tail good live) ?_ suffix)
    intro b hb
    exact fits b (List.mem_cons_of_mem _ hb)

theorem ordered_suffix_transport {root last : Board} {ps qs : List Pair} {cap : Nat}
    (good : ps.Pairwise (compatible root)) (live : ∀ p ∈ ps, Resident root root p)
    (permuted : ps.Perm qs) (fits : ∀ b ∈ prefixes root qs, Peak.bits b ≤ cap)
    (suffix : Peak.LegalRun cap (run root qs) last) :
    ∃ out, Peak.LegalRun cap root out ∧ last.Perm out ∧ Join.finish last = Join.finish out := by
  obtain ⟨grouped, ready⟩ := root_ordered good live
  have reach := (run_perm good live permuted).symm.trans (run_perm good live (ordered_perm root ps).symm)
  obtain ⟨out, hsuffix, eq⟩ := Permutation.legal_run_perm reach suffix
  exact ⟨out, path_prepend grouped ready (optimal_peak good live permuted fits) hsuffix,
    eq, Permutation.finish_perm eq⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Batch
