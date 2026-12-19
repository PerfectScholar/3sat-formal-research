import ResidualPhaseBucketRun
import ResidualPhasePathJoin

/-! Replay the order-based rule and distinguish factor width from interface width. -/
namespace CanonicalResidual.PhaseJoin.Bucket

open Cslib.Logic.PL

private def clauseFactor (r : Clause Nat) : Factor := ([r],[[]])

private def chain : Network := compile (PathFixture.program 8)

set_option maxHeartbeats 1500000 in
theorem path_schedule : decideOnOrder 1 (chain,List.range 9) = some true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem contradictory_path_schedule :
    decideOnOrder 1 (clauseFactor [(0,true)] :: clauseFactor [(1,true)] :: chain,List.range 9) = some false := by
  decide +kernel

theorem incomplete_order_refused : decideOnOrder 1 (chain,List.range 8) = none := by
  decide +kernel

private def edge (i j : Nat) : Factor := clauseFactor [(i,false),(j,false)]

def clique (n : Nat) : Network :=
  (List.range n).flatMap fun i => ((List.range n).filter (· != i)).map (edge i)

private theorem edge_present {n i j : Nat} (left : i < n) (right : j < n) (apart : j ≠ i) :
    edge i j ∈ clique n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr left,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨List.mem_range.mpr right,by simp [apart]⟩)⟩

theorem clique_factor_width (n : Nat) : ∀ f ∈ clique n, (factorNames f).length ≤ 2 := by
  intro f hf
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
  simp [factorNames,edge,clauseFactor,CNF.vars]

theorem clique_all_false (n : Nat) : eval (clique n) (fun _ => false) = true := by
  apply List.all_eq_true.mpr
  intro f hf
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
  simp [evalFactor,edge,clauseFactor,CNF.eval,Clause.eval,Literal.eval]

theorem clique_boundary_lower {n v : Nat} (live : v < n) :
    n - 1 ≤ (boundary (clique n,v)).length := by
  let q : Query := (clique n,v)
  have supplied : (Finset.range n).erase v ⊆ (boundary q).toFinset := by
    intro w h
    obtain ⟨diff,used⟩ := Finset.mem_erase.mp h
    have member := edge_present live (Finset.mem_range.mp used) diff
    have picked : edge v w ∈ incident q :=
      List.mem_filter.mpr ⟨member,by simp [q,touches,factorNames,edge,clauseFactor,CNF.vars]⟩
    have name : w ∈ factorNames (edge v w) := by simp [factorNames,edge,clauseFactor,CNF.vars]
    exact List.mem_toFinset.mpr (mem_boundary.mpr ⟨mem_names.mpr ⟨_,picked,name⟩,diff⟩)
  have lower := (Finset.card_le_card supplied).trans (List.toFinset_card_le (boundary q))
  rwa [Finset.card_erase_of_mem (Finset.mem_range.mpr live),Finset.card_range] at lower

/-- Every active first pivot fails the cap, even though all original factor scopes have size two. -/
theorem clique_no_first_pivot {n k v : Nat} (big : k+1 < n) (live : v < n) :
    step k (clique n,v) = none := by
  have low := clique_boundary_lower live
  have tooWide : ¬ (boundary (clique n,v)).length ≤ k := by omega
  simp only [step,ite_eq_right tooWide]

end CanonicalResidual.PhaseJoin.Bucket

#print axioms CanonicalResidual.PhaseJoin.Bucket.path_schedule
#print axioms CanonicalResidual.PhaseJoin.Bucket.contradictory_path_schedule
#print axioms CanonicalResidual.PhaseJoin.Bucket.incomplete_order_refused
#print axioms CanonicalResidual.PhaseJoin.Bucket.clique_all_false
#print axioms CanonicalResidual.PhaseJoin.Bucket.clique_no_first_pivot
