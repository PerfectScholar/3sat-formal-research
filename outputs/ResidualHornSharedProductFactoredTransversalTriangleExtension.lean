import ResidualHornSharedProductFactoredTransversalTriangleFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle

open Cslib.Logic.PL Cslib.Complexity
open Fans (Adj conflictEdges)

set_option maxRecDepth 19000
set_option maxHeartbeats 4100000

private theorem matched_labels {f : CNF Nat} {x y : Nat} (edge : Adj (conflictEdges (marks f)) x y) :
    ∃ l ∈ marks f, ∃ r ∈ marks f,l.1 = x ∧ r.1 = y ∧ l.2.1 = r.2.1 := by
  have oriented {u v : Nat} (used : (u,v) ∈ conflictEdges (marks f)) :
      ∃ l ∈ marks f, ∃ r ∈ marks f,l.1 = u ∧ r.1 = v ∧ l.2.1 = r.2.1 := by
    obtain ⟨l,hl,tail⟩ := List.mem_flatMap.mp used
    obtain ⟨r,found,eq⟩ := List.mem_map.mp tail
    obtain ⟨hr,opp⟩ := List.mem_filter.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have flip := beq_iff_eq.mp (Bool.and_eq_true_iff.mp opp).2
    have same : l.2.1 = (AffineClauseVolume.opposite r.2).1 :=
      congrArg (fun s : Literal Nat => s.1) flip
    exact ⟨l,hl,r,hr,rfl,rfl,same⟩
  rcases edge with h | h
  · exact oriented h
  · obtain ⟨r,hr,l,hl,a,b,same⟩ := oriented h
    exact ⟨l,hl,r,hr,b,a,same.symm⟩

private theorem distinct_positions {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {j k : Nat} (hj : j < 3) (hk : k < 3)
    (eq : (c.getD j (0,false)).1 = (c.getD k (0,false)).1) : j = k := by
  obtain ⟨a,b,d,rfl,ab,ad,bd⟩ := Clause.isExactThreeDistinct_iff.mp shape
  have jSmall : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have kSmall : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases jSmall with rfl | rfl | rfl <;> rcases kSmall with rfl | rfl | rfl <;>
    simp_all [Ne.symm ab,Ne.symm ad,Ne.symm bd]

theorem at_most_one_neighbour_per_group {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x i j k : Nat} (live : i < f.length+1) (different : x/3 ≠ i) (hj : j < 3) (hk : k < 3)
    (hitJ : Adj (graph f) x (slot i j)) (hitK : Adj (graph f) x (slot i k)) : j = k := by
  have lift (t : Nat) (ht : t < 3) (hit : Adj (graph f) x (slot i t)) :
      Adj (conflictEdges (marks f)) x (slot i t) :=
    external_edges hit (by rwa [Fans.slot_block i ht])
  obtain ⟨l,hl,r,hr,xL,rJ,eqJ⟩ := matched_labels (lift j hj hitJ)
  obtain ⟨l',hl',r',hr',xL',rK,eqK⟩ := matched_labels (lift k hk hitK)
  have root : l = l' := unique_label hl hl' (xL.trans xL'.symm)
  have target : r.2.1 = r'.2.1 := eqJ.symm.trans ((congrArg (fun m : Mark => m.2.1) root).trans eqK)
  cases i with
  | zero =>
    have min := mark_lower hr
    dsimp [slot] at rJ
    omega
  | succ i =>
    have valid : i < f.length := by omega
    let c := f[i]
    have hit : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem valid)
    have view (t : Nat) (ht : t < 3) : mark (c,i) t ∈ marks f :=
      mark_mem.mpr ⟨(c,i),hit,t,ht,rfl⟩
    have sameJ : r = mark (c,i) j := unique_label hr (view j hj) rJ
    have sameK : r' = mark (c,i) k := unique_label hr' (view k hk) rK
    rw [sameJ,sameK] at target
    exact distinct_positions (shape c (List.getElem_mem valid)) hj hk target

theorem two_choices_extend_to_third_group {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x y i : Nat} (live : i < f.length+1) (xOutside : x/3 ≠ i) (yOutside : y/3 ≠ i) :
    ∃ j < 3, ¬ Adj (graph f) x (slot i j) ∧ ¬ Adj (graph f) y (slot i j) := by
  classical
  by_contra! blocked
  have bx (j k : Nat) (hj : j < 3) (hk : k < 3) (different : j ≠ k) :
      ¬ (Adj (graph f) x (slot i j) ∧ Adj (graph f) x (slot i k)) :=
    fun hit => different (at_most_one_neighbour_per_group shape live xOutside hj hk hit.1 hit.2)
  have by' (j k : Nat) (hj : j < 3) (hk : k < 3) (different : j ≠ k) :
      ¬ (Adj (graph f) y (slot i j) ∧ Adj (graph f) y (slot i k)) :=
    fun hit => different (at_most_one_neighbour_per_group shape live yOutside hj hk hit.1 hit.2)
  have x01 := bx 0 1 (by decide) (by decide) (by decide)
  have x02 := bx 0 2 (by decide) (by decide) (by decide)
  have x12 := bx 1 2 (by decide) (by decide) (by decide)
  have y01 := by' 0 1 (by decide) (by decide) (by decide)
  have y02 := by' 0 2 (by decide) (by decide) (by decide)
  have y12 := by' 1 2 (by decide) (by decide) (by decide)
  have h0 := blocked 0 (by decide)
  have h1 := blocked 1 (by decide)
  have h2 := blocked 2 (by decide)
  tauto

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle
