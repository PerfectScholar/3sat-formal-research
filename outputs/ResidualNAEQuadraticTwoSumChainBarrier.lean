import ResidualNAEQuadraticTwoSumMatchRates

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

set_option maxHeartbeats 1400000

def support (es : List Coupling) (ps : List Key) (p : Key) : List Key :=
  ps.filter (fun q => (q != p) && (bias es p q != 0))

def tips (es : List Coupling) (ps : List Key) : List Key :=
  ps.filter (fun p => decide ((support es ps p).length ≤ 1))

private theorem support_mem {es : List Coupling} {ps : List Key} {p q : Key} :
    q ∈ support es ps p ↔ q ∈ ps ∧ q ≠ p ∧ bias es p q ≠ 0 := by simp [support]

private theorem one_of_unique {ps : List Key} (nd : ps.Nodup)
    (same : ∀ p ∈ ps, ∀ q ∈ ps, p = q) : ps.length ≤ 1 := by
  match ps with
  | [] | [_] => simp
  | p::q::tail =>
    have eq := same p (by simp) q (by simp)
    exact ((List.nodup_cons.mp nd).1 (eq.symm ▸ List.mem_cons_self)).elim

private theorem peer_bound {es : List Coupling} {ps peers : List Key} {l : Layout} {p : Key}
    (ok : Match.DegreeOne es ps l) (hp : p ∈ ps)
    (clean : peers.Nodup) (sub : peers ⊆ ps) (away : p ∉ peers)
    (sparse : (support es ps p).length ≤ 2) (nonzero : ∀ q ∈ peers, rate l p q ≠ 0) :
    peers.length ≤ 3 := by
  let used : Key → Bool := fun q => bias es p q != 0
  have size := List.length_eq_length_filter_add (l := peers) used
  have live : (peers.filter used).length ≤ 2 := by
    apply (List.Nodup.length_le_of_subset (clean.filter _)
      (l₂ := support es ps p) ?_).trans sparse
    intro q h
    obtain ⟨seen,active⟩ := List.mem_filter.mp h
    exact support_mem.mpr ⟨sub seen,fun eq => away (eq ▸ seen),by simpa [used] using active⟩
  have zero : (peers.filter (!used ·)).length ≤ 1 := by
    apply one_of_unique (clean.filter _)
    intro q hq r hr
    obtain ⟨seenQ,zq⟩ := List.mem_filter.mp hq
    obtain ⟨seenR,zr⟩ := List.mem_filter.mp hr
    have eqQ : bias es p q = 0 := by simpa [used] using zq
    have eqR : bias es p r = 0 := by simpa [used] using zr
    exact ok p hp q (sub seenQ) r (sub seenR) (fun eq => away (eq ▸ seenQ))
      (fun eq => away (eq ▸ seenR)) (by rw [eqQ]; exact (nonzero q seenQ).symm)
      (by rw [eqR]; exact (nonzero r seenR).symm)
  omega

private theorem impossible_large_side {es : List Coupling} {ps : List Key} {l : Layout}
    (nd : ps.Nodup) (small : ∀ p ∈ ps, (support es ps p).length ≤ 2)
    (few : (tips es ps).length ≤ 2) (wide : 5 ≤ (ps.filter l.1.contains).length)
    (ok : Match.DegreeOne es ps l) : False := by
  let side := ps.filter l.1.contains
  have sideND : side.Nodup := nd.filter _
  have sideIn {p : Key} (h : p ∈ side) : p ∈ ps ∧ l.1.contains p = true := List.mem_filter.mp h
  have pop : side ≠ [] := by intro h; change 5 ≤ side.length at wide; simp [h] at wide
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil side pop
  have base : l.2.1 = 0 := by
    by_contra nonzero
    have upper := peer_bound (peers := side.erase p) ok (sideIn hp).1
      (sideND.erase p) (fun _ h => (sideIn (List.erase_subset h)).1)
      sideND.not_mem_erase (small p (sideIn hp).1) (fun q h => by
        simpa only [rate,(sideIn hp).2,(sideIn (List.erase_subset h)).2,ite_true] using nonzero)
    rw [List.length_erase_of_mem hp] at upper
    change 5 ≤ side.length at wide
    omega
  have cross (q : Key) (hq : q ∈ ps) (outside : l.1.contains q = false) : l.2.2.2 = 0 := by
    by_contra nonzero
    have upper := peer_bound (peers := side) ok hq sideND (fun _ h => (sideIn h).1)
      (fun h => Bool.noConfusion (outside.symm.trans (sideIn h).2)) (small q hq) (fun r hr => by
        simpa only [rate,outside,Bool.false_eq_true,(sideIn hr).2,ite_false,ite_true] using nonzero)
    change 5 ≤ side.length at wide
    omega
  have interior : ∃ q ∈ side, 1 < (support es ps q).length := by
    by_contra none
    have contained : side ⊆ tips es ps := by
      intro q h
      refine List.mem_filter.mpr ⟨(sideIn h).1,decide_eq_true ?_⟩
      exact Nat.le_of_not_gt (fun high => none ⟨q,h,high⟩)
    have size := sideND.length_le_of_subset contained
    change 5 ≤ side.length at wide
    omega
  obtain ⟨r,hr,high⟩ := interior
  obtain ⟨raw,inClass⟩ := sideIn hr
  have incident (q : Key) (hq : q ∈ ps) : rate l r q = 0 := by
    simp only [rate,inClass,ite_true]
    cases off : l.1.contains q
    · simpa [off] using cross q hq off
    · simpa [off] using base
  have tiny : (support es ps r).length ≤ 1 := by
    apply one_of_unique (nd.filter _)
    intro q qIn u uIn
    obtain ⟨hq,neQ,activeQ⟩ := support_mem.mp qIn
    obtain ⟨hu,neU,activeU⟩ := support_mem.mp uIn
    exact ok r raw q hq u hu neQ neU (incident q hq ▸ activeQ) (incident u hu ▸ activeU)
  omega

theorem sparse_support_outside_matching {es : List Coupling} {ps : List Key}
    (nd : ps.Nodup) (big : 9 ≤ ps.length) (small : ∀ p ∈ ps, (support es ps p).length ≤ 2)
    (few : (tips es ps).length ≤ 2) : ¬ ∃ l, Match.DegreeOne es ps l := by
  rintro ⟨l,d⟩
  by_cases wide : 5 ≤ (ps.filter l.1.contains).length
  · exact impossible_large_side nd small few wide d
  let other := Match.complement ps l
  have size := List.length_eq_length_filter_add (l := ps) l.1.contains
  have otherSize : 5 ≤ (ps.filter other.1.contains).length := by
    have same : ps.filter other.1.contains = ps.filter (fun p => !l.1.contains p) := by
      apply List.filter_congr
      intro p hp
      apply Bool.eq_iff_iff.mpr
      simp [other,Match.complement,hp]
    rw [same]
    omega
  have otherD : Match.DegreeOne es ps other := by
    intro p hp q hq r hr qp rp offQ offR
    exact d p hp q hq r hr qp rp
      (by simpa only [other,Match.complement_rates l hp hq] using offQ)
      (by simpa only [other,Match.complement_rates l hp hr] using offR)
  exact impossible_large_side nd small few otherSize otherD

#print axioms sparse_support_outside_matching

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
