import ResidualProbeSharedSeedPairLeavesNative
import ResidualProbeSharedSeedPairStarCoverage

/-! Check the growing replay bottleneck and the isolated-edge tie. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Edge.Coverage (full4 full5 clique_boundary)
open Star.Coverage (fan fan_drop clique_minimum)
open Pivot (neighbors neighbors_iff drop)

private theorem core_bounds : ∀ e ∈ edges full5,e.1 ≤ 4 ∧ e.2 ≤ 4 := by decide

private theorem core_neighbors (v : Nat) (hv : v ≤ 4) :
    ∃ a b : Nat,a ≠ b ∧ a ∈ neighbors (edges full5) v ∧ b ∈ neighbors (edges full5) v := by
  interval_cases v
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private theorem fan_core_none {v : Nat} (k : Nat) (hv : v ≤ 4) : mate (fan k) v = none := by
  cases m : mate (fan k) v with
  | none => rfl
  | some u =>
    obtain ⟨a,b,different,first,second⟩ := core_neighbors v hv
    have enlarge (x : Nat) (hx : x ∈ neighbors (edges full5) v) : x ∈ neighbors (fan k) v :=
      neighbors_iff.mpr ((neighbors_iff.mp hx).imp (List.mem_append_left _) (List.mem_append_left _))
    have one := (mate_some.mp m).1
    have first' := List.mem_singleton.mp (one ▸ enlarge a first)
    have second' := List.mem_singleton.mp (one ▸ enlarge b second)
    exact (different (first'.trans second'.symm)).elim

private theorem fan_leaf_mate {k i : Nat} (hi : i < k) : mate (fan k) (5+i) = some 4 := by
  have leafEdge : (4,5+i) ∈ fan k :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun j => (4,5+j)) (List.mem_range.mpr hi))
  have hasCenter : 4 ∈ neighbors (fan k) (5+i) := neighbors_iff.mpr (Or.inr leafEdge)
  have onlyCenter (x : Nat) (hx : x ∈ neighbors (fan k) (5+i)) : x = 4 := by
    have out (e : Nat × Nat) (he : e ∈ fan k) (large : e.1 = 5+i ∨ e.2 = 5+i) :
        e.1 = 4 ∧ e.2 = 5+i := by
      rcases List.mem_append.mp he with core | extra
      · have ⟨u,v⟩ := core_bounds e core
        rcases large with h | h <;> omega
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp extra
        change 4 = 5+i ∨ 5+j = 5+i at large
        exact ⟨rfl,large.resolve_left (by omega)⟩
    rcases neighbors_iff.mp hx with forward | reverse
    · have impossible := (out (5+i,x) forward (Or.inl rfl)).1
      omega
    · exact (out (x,5+i) reverse (Or.inr rfl)).1
  refine mate_some.mpr ⟨?_,by omega⟩
  apply List.Perm.eq_singleton
  refine (List.perm_ext_iff_of_nodup (Pivot.neighbors_nodup _ _) (by simp)).mpr (fun x => ?_)
  exact ⟨fun hx => List.mem_singleton.mpr (onlyCenter x hx),fun hx =>
    (List.mem_singleton.mp hx).symm ▸ hasCenter⟩

private theorem fan_vertex_shape {k v : Nat} (hv : v ∈ vertices (fan k)) :
    v ≤ 4 ∨ ∃ j < k,v = 5+j := by
  obtain ⟨e,he,endpoint⟩ := vertices_iff.mp hv
  rcases List.mem_append.mp he with core | extra
  · obtain ⟨a,b⟩ := core_bounds e core
    exact Or.inl (endpoint.elim (fun eq => eq.symm ▸ a) (fun eq => eq.symm ▸ b))
  · obtain ⟨i,range,rfl⟩ := List.mem_map.mp extra
    exact endpoint.elim (fun eq => Or.inl (eq.symm ▸ Nat.le_refl 4))
      (fun eq => Or.inr ⟨i,List.mem_range.mp range,eq⟩)

theorem fan_hubs {k : Nat} (positive : 0 < k) : hubs (fan k) = [4] := by
  have center : 4 ∈ hubs (fan k) := by
    have edge : (4,5+0) ∈ fan k :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun j => (4,5+j)) (List.mem_range.mpr positive))
    exact hub_iff.mpr ⟨5+0,vertices_iff.mpr ⟨(4,5+0),edge,Or.inr rfl⟩,
      by simp [offer,fan_leaf_mate positive,fan_core_none k (Nat.le_refl 4)]⟩
  have only (u : Nat) (hu : u ∈ hubs (fan k)) : u = 4 := by
    obtain ⟨v,hv,found⟩ := hub_iff.mp hu
    have paired := (offer_some found).1
    rcases fan_vertex_shape hv with core | ⟨i,hi,rfl⟩
    · rw [fan_core_none k core] at paired
      cases paired
    · rw [fan_leaf_mate hi] at paired
      exact (Option.some.inj paired).symm
  apply List.Perm.eq_singleton
  refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr (fun u => ?_)
  exact ⟨fun hu => List.mem_singleton.mpr (only u hu),fun hu =>
    (List.mem_singleton.mp hu).symm ▸ center⟩

theorem fan_reduced {k : Nat} (positive : 0 < k) : reduced (fan k) = (edges full4,1) := by
  simp [reduced,fan_hubs positive,fan_drop]

private theorem clique4_star : Star.minimum (edges full4) = some 3 := by
  have one : Components.split (edges full4) = [edges full4] := by decide +kernel
  have old := clique_boundary.1
  cases h : Edge.localMinimum (edges full4) with
  | none =>
    simp [Edge.minimum,one,Components.sumCosts,h] at old
  | some n =>
    have eq : n = 3 := by simpa [Edge.minimum,one,Components.sumCosts,h] using old
    simp [Star.minimum,one,Star.localMinimum,Components.sumCosts,h,eq]

theorem fan_minimum {k : Nat} (positive : 0 < k) : minimum (fan k) = some 4 := by
  simp [minimum,fan_reduced positive,clique4_star]

def orderedPairs : Edges := [(1,0),(0,1),(1,0),(6,5),(5,6)]

theorem isolated_edge_control :
    hubs orderedPairs = [0,5] ∧ reroute orderedPairs 1 = 0 ∧ reroute orderedPairs 6 = 5 ∧
      reroute orderedPairs 0 = 0 ∧ reduced orderedPairs = ([],2) ∧ minimum orderedPairs = some 2 := by
  decide +kernel

private def largerCore : Edges := edges full5 ++ [(0,5),(1,5),(2,5),(3,5),(4,5)]
def largerWithLeaf : Edges := largerCore ++ [(5,6)]

theorem larger_reduced : reduced largerWithLeaf = (edges full5,1) := by decide +kernel

theorem larger_minimum : minimum largerWithLeaf = some 5 := by
  simp [minimum,larger_reduced,clique_minimum]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Coverage
