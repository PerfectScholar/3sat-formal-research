import ResidualNAEQuadraticTwoSumForestEntry
import ResidualNAEQuadraticTwoSumSparseLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

set_option maxHeartbeats 1150000

private theorem only_one {ps : List Key} (nd : ps.Nodup)
    (equal : ∀ x ∈ ps, ∀ y ∈ ps, x = y) : ps.length ≤ 1 := by
  cases ps with
  | nil => simp
  | cons p ps =>
    cases ps with
    | nil => simp
    | cons q qs =>
      have eq := equal p List.mem_cons_self q (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ((List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)).elim

theorem distinct_row_bound {es : List Coupling} {ps peers : List Key} {p : Key} {l : Layout} {d : Nat}
    (clean : peers.Nodup) (sub : peers ⊆ ps) (atRoot : p ∈ ps) (away : p ∉ peers)
    (different : ∀ x ∈ peers, ∀ y ∈ peers, bias es p x = bias es p y → x = y)
    (degree : Sparse.BoundedDegree d es ps l) : peers.length ≤ d+2 := by
  let miss (q : Key) := bias es p q != rate l p q
  let exacts := peers.filter fun q => !(miss q)
  have bad : (peers.filter miss).length ≤ d := by
    apply (List.Nodup.length_le_of_subset (clean.filter _) (l₂ := Match.neighbours es l ps p) ?_).trans (degree p atRoot)
    intro q hq
    obtain ⟨inPeers,no⟩ := List.mem_filter.mp hq
    exact Sparse.neighbour_mem.mpr ⟨sub inPeers,fun eq => away (eq ▸ inPeers),by simpa [miss] using no⟩
  have exact_clean : exacts.Nodup := clean.filter _
  have good (cls : Bool) : (exacts.filter (fun q => l.1.contains q == cls)).length ≤ 1 := by
    refine only_one (exact_clean.filter _) ?_
    intro x hx y hy
    obtain ⟨xOk,xTag⟩ := List.mem_filter.mp hx
    obtain ⟨yOk,yTag⟩ := List.mem_filter.mp hy
    obtain ⟨xSeen,xMatch⟩ := List.mem_filter.mp xOk
    obtain ⟨ySeen,yMatch⟩ := List.mem_filter.mp yOk
    have xRate : bias es p x = rate l p x := by simpa [miss] using xMatch
    have yRate : bias es p y = rate l p y := by simpa [miss] using yMatch
    have label : l.1.contains x = l.1.contains y := (beq_iff_eq.mp xTag).trans (beq_iff_eq.mp yTag).symm
    exact different x xSeen y ySeen (by rw [xRate,yRate]; simp only [rate,label])
  have split := List.length_eq_length_filter_add (l := exacts) l.1.contains
  have first := good true
  have second := good false
  simp only [beq_true,beq_false] at first second
  have exactBound : exacts.length ≤ 2 := split.trans_le (Nat.add_le_add first second)
  have all := List.length_eq_length_filter_add (l := peers) miss
  change peers.length = (peers.filter miss).length+exacts.length at all
  omega

#print axioms distinct_row_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
