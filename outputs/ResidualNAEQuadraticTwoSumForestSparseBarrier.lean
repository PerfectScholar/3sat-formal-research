import ResidualNAEQuadraticTwoSumForestRecoverLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Sparse (adjacency BoundedDegree)

set_option maxHeartbeats 1600000

private def zero : Layout := ([],(0,0,0))

private theorem peer_bound {d : Nat} {es : List Coupling} {ps xs : List Key} {p : Key} {l : Layout}
    (sparse : BoundedDegree d es ps zero) (nd : xs.Nodup) (sub : xs ⊆ ps) (hp : p ∈ ps) (away : p ∉ xs)
    (nonzero : ∀ q ∈ xs, rate l p q ≠ 0) (tip : Tip (adjacency es l) xs p) : xs.length ≤ d+1 := by
  let test (q : Key) := (q != p) && adjacency es l p q
  have cap : (xs.filter (fun q => !(test q))).length ≤ d := by
    apply ((nd.filter _).length_le_of_subset (l₂ := Match.neighbours es zero ps p) ?_).trans (sparse p hp)
    intro q hq
    obtain ⟨inList,clear⟩ := List.mem_filter.mp hq
    have ne : q ≠ p := fun same => away (same ▸ inList)
    have neB : (q != p) = true := bne_iff_ne.mpr ne
    have good : bias es p q = rate l p q := Sparse.agrees_of_no_edge ne (by
      apply Bool.eq_false_iff.mpr
      intro edge
      simp only [test,neB,edge,Bool.true_and,Bool.not_true,Bool.false_eq_true] at clear)
    exact Sparse.neighbour_mem.mpr ⟨sub inList,ne,good ▸ nonzero q inList⟩
  have count := List.length_eq_length_filter_add (l := xs) test
  change (xs.filter test).length ≤ 1 at tip
  omega

theorem wide_rate_zero {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (sparse : BoundedDegree d es ps zero) (nd : ps.Nodup) (shape : HasForest es ps l)
    (wide : d+2 < (ps.filter l.1.contains).length) : l.2.1 = 0 := by
  let xs := ps.filter l.1.contains
  have empty : xs ≠ [] := fun h => by change d+2 < xs.length at wide; simp only [h,List.length_nil] at wide; omega
  obtain ⟨p,hp,tip⟩ := has_tip (peelable_filter shape l.1.contains) empty
  by_contra nr
  have clean : xs.Nodup := nd.filter _
  have missing := clean.not_mem_erase (a := p)
  have bound := peer_bound sparse (clean.erase p)
    (fun q h => List.filter_sublist.subset (List.erase_subset h)) (List.filter_sublist.subset hp) missing
    (fun q h => by
      simp only [rate,(List.mem_filter.mp hp).2,(List.mem_filter.mp (List.erase_subset h)).2,ite_true]
      exact nr)
    (tip_sublist (List.erase_sublist ..) tip)
  have large : d+2 < xs.length := wide
  rw [List.length_erase_of_mem hp] at bound
  omega

theorem wide_cross_zero {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (sparse : BoundedDegree d es ps zero) (nd : ps.Nodup) (shape : HasForest es ps l)
    (left : d+1 < (ps.filter l.1.contains).length)
    (right : d+1 < (ps.filter (fun p => !(l.1.contains p))).length) : l.2.2.2 = 0 := by
  have alive : ps ≠ [] := by intro eq; simp [eq] at left
  obtain ⟨p,hp,tip⟩ := has_tip shape alive
  by_contra nz
  cases own : l.1.contains p with
  | false =>
    have away : p ∉ ps.filter l.1.contains := fun seen => by
      have yes := (List.mem_filter.mp seen).2
      rw [own] at yes
      cases yes
    have bound := peer_bound sparse (nd.filter _) List.filter_sublist.subset hp away
      (fun q h => by simp only [rate,own,(List.mem_filter.mp h).2,ite_true]; exact nz)
      (tip_sublist List.filter_sublist tip)
    omega
  | true =>
    let other := ps.filter fun p => !(l.1.contains p)
    have away : p ∉ other := fun seen => by
      have yes := (List.mem_filter.mp seen).2
      rw [own] at yes
      cases yes
    have bound := peer_bound sparse (nd.filter _) List.filter_sublist.subset hp away
      (fun q (h : q ∈ other) => by
        have label : l.1.contains q = false := by simpa using (List.mem_filter.mp h).2
        simp only [rate,own,label,ite_true]
        exact nz)
      (tip_sublist List.filter_sublist tip)
    have big : d+1 < other.length := right
    omega

private theorem zero_flip {d : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (sparse : BoundedDegree d es ps zero) (nd : ps.Nodup) (shape : HasForest es ps l)
    (few : (ps.filter (fun p => !(l.1.contains p))).length ≤ d+2) (all : 2*(d+2) < ps.length)
    (robust : ∀ removed : List Key, removed.length ≤ d+2 →
      ¬ HasForest es (ps.filter (fun p => !(removed.contains p))) zero) : False := by
  let side := ps.filter l.1.contains
  let other := ps.filter fun p => !(l.1.contains p)
  have slices : ps.length = side.length+other.length := List.length_eq_length_filter_add l.1.contains
  have big : d+2 < side.length := by change other.length ≤ d+2 at few; omega
  have rateZero := wide_rate_zero sparse nd shape big
  have strip : ps.filter (fun p => !(other.contains p)) = side := by
    unfold side
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp [other,hp]
  apply robust other few
  rw [strip]
  apply transfer (peelable_filter shape l.1.contains)
  intro p hp q hq _ ok
  change bias es p q = 0
  simpa only [rate,(List.mem_filter.mp hp).2,(List.mem_filter.mp hq).2,ite_true,rateZero] using ok

theorem no_forest_after_resilient_cycles {d : Nat} {es : List Coupling} {ps : List Key}
    (sparse : BoundedDegree d es ps zero) (nd : ps.Nodup) (all : 2*(d+2) < ps.length)
    (robust : ∀ removed : List Key, removed.length ≤ d+2 →
      ¬ HasForest es (ps.filter (fun p => !(removed.contains p))) zero) (l : Layout) : ¬ HasForest es ps l := by
  intro shape
  let other := Match.complement ps l
  have swapped : HasForest es ps other := transfer shape (fun p hp q hq _ eq => by rwa [Match.complement_rates l hp hq])
  have label (p : Key) (hp : p ∈ ps) : other.1.contains p = !(l.1.contains p) := by
    change (ps.filter (fun q => !(l.1.contains q))).contains p = _
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    simp only [hp,true_and]
  have side : ps.filter other.1.contains = ps.filter (fun p => !(l.1.contains p)) :=
    List.filter_congr label
  have otherSide : ps.filter (fun p => !(other.1.contains p)) = ps.filter l.1.contains := by
    apply List.filter_congr
    intro p hp
    rw [label p hp,Bool.not_not]
  by_cases big : d+2 < (ps.filter l.1.contains).length
  · by_cases wide : d+2 < (ps.filter (fun p => !(l.1.contains p))).length
    · have a := wide_rate_zero sparse nd shape big
      have b : other.2.1 = 0 := wide_rate_zero sparse nd swapped (side.symm ▸ wide)
      have c := wide_cross_zero sparse nd shape (by omega) (by omega)
      have allZero : HasForest es ps zero := transfer shape (fun p hp q hq nee eq => by
        have bz : l.2.2.1 = 0 := b
        simpa [zero,rate,a,bz,c] using eq)
      exact robust [] (by simp) (by simpa using allZero)
    · exact zero_flip sparse nd shape (by omega) all robust
  · exact zero_flip sparse nd swapped (otherSide.symm ▸ (by omega : (ps.filter l.1.contains).length ≤ d+2)) all robust

#print axioms wide_rate_zero
#print axioms wide_cross_zero
#print axioms no_forest_after_resilient_cycles

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
