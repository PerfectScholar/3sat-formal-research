import ResidualNAEQuadraticTwoSumSparseLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

set_option maxHeartbeats 1600000

private def zero : Layout := ([],(0,0,0))

private theorem restrict_rates {d : Nat} {es : List Coupling} {ps xs : List Key} {l l' : Layout}
    (source : BoundedDegree d es ps l) (nd : xs.Nodup) (sub : xs ⊆ ps)
    (rates : ∀ p ∈ xs, ∀ q ∈ xs, rate l p q = rate l' p q) : BoundedDegree d es xs l' := by
  intro p hp
  apply ((nd.filter _).length_le_of_subset (l₂ := Match.neighbours es l ps p) ?_).trans (source p (sub hp))
  intro q hq
  obtain ⟨hq,ne,nz⟩ := neighbour_mem.mp hq
  exact neighbour_mem.mpr ⟨sub hq,ne,by rwa [rates p hp q hq]⟩

theorem degree_restrict {d : Nat} {es : List Coupling} {ps xs : List Key} {l : Layout}
    (source : BoundedDegree d es ps l) (nd : xs.Nodup) (sub : xs ⊆ ps) : BoundedDegree d es xs l :=
  restrict_rates source nd sub (fun _ _ _ _ => rfl)

private theorem peer_bound {d k : Nat} {es : List Coupling} {ps xs : List Key} {p : Key} {l : Layout}
    (raw : BoundedDegree d es ps zero) (shifted : BoundedDegree k es ps l)
    (nd : xs.Nodup) (sub : xs ⊆ ps) (hp : p ∈ ps) (away : p ∉ xs)
    (nonzero : ∀ q ∈ xs, rate l p q ≠ 0) : xs.length ≤ d+k := by
  let differs (q : Key) := bias es p q != rate l p q
  have rawCap : (xs.filter (fun q => !(differs q))).length ≤ d := by
    apply ((nd.filter _).length_le_of_subset (l₂ := Match.neighbours es zero ps p) ?_).trans (raw p hp)
    intro q hq
    obtain ⟨mem,agree⟩ := List.mem_filter.mp hq
    have eq : bias es p q = rate l p q := by simpa [differs] using agree
    exact neighbour_mem.mpr ⟨sub mem,fun same => away (same ▸ mem),eq ▸ nonzero q mem⟩
  have shiftedCap : (xs.filter differs).length ≤ k := by
    apply ((nd.filter _).length_le_of_subset (l₂ := Match.neighbours es l ps p) ?_).trans (shifted p hp)
    intro q hq
    obtain ⟨mem,diff⟩ := List.mem_filter.mp hq
    exact neighbour_mem.mpr ⟨sub mem,fun same => away (same ▸ mem),bne_iff_ne.mp diff⟩
  have count := List.length_eq_length_filter_add (l := xs) differs
  omega

theorem wide_side_rate_zero {d k : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (raw : BoundedDegree d es ps zero) (shifted : BoundedDegree k es ps l) (nd : ps.Nodup)
    (wide : d+k+1 < (ps.filter l.1.contains).length) : l.2.1 = 0 := by
  let side := ps.filter l.1.contains
  have live : side ≠ [] := fun eq => by change d+k+1 < side.length at wide; rw [eq] at wide; simp at wide
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil side live
  by_contra nz
  have clean : side.Nodup := nd.filter _
  have bound := peer_bound raw shifted (clean.erase p)
    (fun q h => List.filter_sublist.subset (List.erase_subset h)) (List.filter_sublist.subset hp)
    (clean.not_mem_erase (a := p)) (fun q h => by
      simpa only [rate,(List.mem_filter.mp hp).2,(List.mem_filter.mp (List.erase_subset h)).2,ite_true] using nz)
  change d+k+1 < side.length at wide
  rw [List.length_erase_of_mem hp] at bound
  omega

private theorem wide_cross_rate_zero {d k : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (raw : BoundedDegree d es ps zero) (shifted : BoundedDegree k es ps l) (nd : ps.Nodup)
    (left : d+k < (ps.filter l.1.contains).length)
    (right : d+k < (ps.filter (fun p => !(l.1.contains p))).length) : l.2.2.2 = 0 := by
  let side := ps.filter l.1.contains
  let other := ps.filter fun p => !(l.1.contains p)
  have live : side ≠ [] := fun eq => by change d+k < side.length at left; rw [eq] at left; simp at left
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil side live
  have on : l.1.contains p = true := (List.mem_filter.mp hp).2
  have away : p ∉ other := fun hit => by
    have off : (!(l.1.contains p)) = true := (List.mem_filter.mp hit).2
    rw [on] at off
    cases off
  by_contra nz
  have bound := peer_bound raw shifted (nd.filter (fun p => !(l.1.contains p)))
    List.filter_sublist.subset (List.filter_sublist.subset hp) away (fun q h => by
      have off : l.1.contains q = false := by simpa using (List.mem_filter.mp h).2
      simpa only [rate,on,off,ite_true,ite_false,Bool.false_eq_true] using nz)
  change other.length ≤ d+k at bound
  change d+k < other.length at right
  omega

private theorem small_side_impossible {d k : Nat} {es : List Coupling} {ps : List Key} {l : Layout}
    (raw : BoundedDegree d es ps zero) (shifted : BoundedDegree k es ps l) (nd : ps.Nodup)
    (large : 2*(d+k+1) < ps.length) (small : (ps.filter (fun p => !(l.1.contains p))).length ≤ d+k+1)
    (robust : ∀ removed : List Key, removed.length ≤ d+k+1 →
      ¬BoundedDegree k es (ps.filter (fun p => !(removed.contains p))) zero) : False := by
  let other := ps.filter fun p => !(l.1.contains p)
  have slices := List.length_eq_length_filter_add (l := ps) l.1.contains
  have wide : d+k+1 < (ps.filter l.1.contains).length := by omega
  have clear := wide_side_rate_zero raw shifted nd wide
  have remain : ps.filter (fun p => !(other.contains p)) = ps.filter l.1.contains := by
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp [other,hp]
  apply robust other small
  rw [remain]
  apply restrict_rates shifted (nd.filter _) List.filter_sublist.subset
  intro p hp q hq
  simp only [rate,zero,(List.mem_filter.mp hp).2,(List.mem_filter.mp hq).2,ite_true,clear,List.contains_nil,
    Bool.false_eq_true,ite_false]

theorem no_bounded_degree_after_resilient_core {d k : Nat} {es : List Coupling} {ps : List Key}
    (raw : BoundedDegree d es ps zero) (nd : ps.Nodup) (large : 2*(d+k+1) < ps.length)
    (robust : ∀ removed : List Key, removed.length ≤ d+k+1 →
      ¬BoundedDegree k es (ps.filter (fun p => !(removed.contains p))) zero)
    (l : Layout) : ¬BoundedDegree k es ps l := by
  intro shifted
  let swapped := Match.complement ps l
  have flips : BoundedDegree k es ps swapped := restrict_rates shifted nd (fun _ h => h)
    (fun _ hp _ hq => (Match.complement_rates l hp hq).symm)
  have label (p : Key) (hp : p ∈ ps) : swapped.1.contains p = !(l.1.contains p) := by
    change (ps.filter (fun q => !(l.1.contains q))).contains p = _
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    simp only [hp,true_and]
  have side : ps.filter swapped.1.contains = ps.filter (fun p => !(l.1.contains p)) := List.filter_congr label
  have otherSide : ps.filter (fun p => !(swapped.1.contains p)) = ps.filter l.1.contains := by
    apply List.filter_congr
    intro p hp
    rw [label p hp,Bool.not_not]
  by_cases left : d+k+1 < (ps.filter l.1.contains).length
  · by_cases right : d+k+1 < (ps.filter (fun p => !(l.1.contains p))).length
    · have a := wide_side_rate_zero raw shifted nd left
      have b : l.2.2.1 = 0 := wide_side_rate_zero raw flips nd (side.symm ▸ right)
      have c := wide_cross_rate_zero raw shifted nd (by omega) (by omega)
      have allZero : BoundedDegree k es ps zero := restrict_rates shifted nd (fun _ h => h) (fun p _ q _ => by
        simp [rate,zero,a,b,c])
      exact robust [] (by simp) (by simpa using allZero)
    · exact small_side_impossible raw shifted nd large (by omega) robust
  · exact small_side_impossible raw flips nd large
      (otherSide.symm ▸ (by omega : (ps.filter l.1.contains).length ≤ d+k+1)) robust

#print axioms degree_restrict
#print axioms wide_side_rate_zero
#print axioms no_bounded_degree_after_resilient_core

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
