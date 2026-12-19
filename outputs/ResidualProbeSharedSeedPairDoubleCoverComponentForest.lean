import ResidualProbeSharedSeedPairDoubleCoverComponentPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch

open Pivot (Exact)
open Cslib.Logic.PL Cslib.Complexity

private theorem same_edges_exact {g h : Edges} {n : Nat} (same : ∀ e, e ∈ g ↔ e ∈ h) (cert : Exact g n) :
    Exact h n := by
  obtain ⟨⟨t,legal,cover,size⟩,lower⟩ := cert
  have move (t : Finset Nat) : edgeCover g t ↔ edgeCover h t := by simp only [edgeCover,same]
  refine ⟨⟨t,?_,(move _).mp cover,size⟩,fun s hit => lower s ((move _).mpr hit)⟩
  intro x hx
  exact List.mem_toFinset.mpr (Pivot.vertices_mono (fun e he => (same e).mp he) (List.mem_toFinset.mp (legal hx)))

private theorem exact_cost_unique {g : Edges} {m n : Nat} (a : Exact g m) (b : Exact g n) : m = n := by
  obtain ⟨s,_,coversS,countS⟩ := a.1
  obtain ⟨t,_,coversT,countT⟩ := b.1
  exact Nat.le_antisymm (countT ▸ a.2 _ coversT) (countS ▸ b.2 _ coversS)

theorem exact_sum_parts (parts : List Edges) (price : Edges → Nat)
    (separate : parts.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset)
    (correct : ∀ g ∈ parts, Exact g (price g)) : Exact parts.flatten (parts.map price).sum := by
  induction parts with
  | nil => exact ⟨⟨∅,Finset.empty_subset _,by simp [edgeCover],rfl⟩,fun _ _ => Nat.zero_le _⟩
  | cons g tail ih =>
    obtain ⟨left,rest⟩ := List.pairwise_cons.mp separate
    have apart : Disjoint (vertices g).toFinset (vertices tail.flatten).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x now later
      obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨part,used,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (left part used) now (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,side⟩))
    exact Components.exact_append apart (correct g (by simp)) (ih rest (fun h used => correct h (List.mem_cons_of_mem _ used)))

private theorem lifted_apart {g h : Edges} (apart : Disjoint (vertices g).toFinset (vertices h).toFinset) :
    Disjoint (vertices (lifted g)).toFinset (vertices (lifted h)).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hd tl
  obtain ⟨a,ha,la⟩ := lifted_name (List.mem_toFinset.mp hd)
  obtain ⟨b,hb,lb⟩ := lifted_name (List.mem_toFinset.mp tl)
  have same : a = b := by
    rcases la with l | l <;> rcases lb with r | r <;>
      have eq := l.symm.trans r <;> simp only [leftCopy,rightCopy] at eq <;> omega
  exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (same.symm ▸ hb))

private theorem flatten_lifted (parts : List Edges) : (parts.map lifted).flatten = lifted parts.flatten := by
  induction parts with
  | nil => rfl
  | cons g tail ih => simp only [List.map_cons,List.flatten_cons,ih,lifted,List.flatMap_append]

def totalRelaxation (parts : List Edges) : Nat := (parts.map relaxation).sum

def totalGap (parts : List Edges) : Nat := (parts.map gap).sum

theorem split_relaxation_eq (g : Edges) : relaxation g = totalRelaxation (Components.split g) := by
  let parts := Components.split g
  have apart : (parts.map lifted).Pairwise (fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset) :=
    List.pairwise_map.mpr ((Components.split_disjoint g).imp (fun h => lifted_apart h))
  let price : Edges → Nat := fun liftedEdges => (pairMinimum liftedEdges).getD 0
  have valid (e : Edges) (used : e ∈ parts.map lifted) : Exact e (price e) := by
    obtain ⟨part,_,rfl⟩ := List.mem_map.mp used
    exact relaxation_exact part
  have total : Exact (parts.map lifted).flatten (totalRelaxation parts) := by
    have cert := exact_sum_parts (parts.map lifted) price apart valid
    rw [List.map_map] at cert
    change Exact (parts.map lifted).flatten ((parts.map (fun g => (pairMinimum (lifted g)).getD 0)).sum) at cert
    exact cert
  have unfolded : Exact (lifted parts.flatten) (totalRelaxation parts) := by rwa [flatten_lifted] at total
  have same (e : Nat × Nat) : e ∈ lifted parts.flatten ↔ e ∈ lifted g := by
    simp only [lifted,List.mem_flatMap,parts,Components.split_edges]
  exact exact_cost_unique (relaxation_exact g) (same_edges_exact same unfolded)

theorem split_minimum_exact (g : Edges) : Exact g (((Components.split g).map minimumCost).sum) :=
  same_edges_exact (Components.split_edges g)
    (exact_sum_parts _ minimumCost (Components.split_disjoint g) (fun e _ => minimum_cost_exact e))

theorem total_gap_add (parts : List Edges) :
    totalRelaxation parts+totalGap parts = 2*(parts.map minimumCost).sum := by
  induction parts with
  | nil => rfl
  | cons g tail ih =>
    have head := gap_add_relaxation g
    change (relaxation g+totalRelaxation tail)+(gap g+totalGap tail) = 2*(minimumCost g+(tail.map minimumCost).sum)
    omega

theorem split_gap_eq (g : Edges) : gap g = totalGap (Components.split g) := by
  have minEq := exact_cost_unique (minimum_cost_exact g) (split_minimum_exact g)
  have all := total_gap_add (Components.split g)
  have localPart := gap_add_relaxation g
  rw [← split_relaxation_eq g,← minEq] at all
  omega

def componentLimit (g : Edges) (remaining : Nat) : Nat :=
  min (vertices g).length ((relaxation g+remaining)/2)

theorem component_limit_exact (g : Edges) (remaining : Nat) :
    minimumCost g ≤ componentLimit g remaining ↔ gap g ≤ remaining := by
  have fit := minimum_cost_le_active g
  have relation := gap_add_relaxation g
  rw [componentLimit,le_min_iff,and_iff_right fit]
  omega

def spend : List Edges → Nat → SearchResult
  | [],_ => (true,0)
  | g::tail,remaining =>
    let price := cappedPrice g (componentLimit g remaining)
    match price.1 with
    | none => (false,price.2)
    | some cost =>
      let next := spend tail (remaining-(2*cost-relaxation g))
      (next.1,price.2+next.2)

theorem spend_exact (parts : List Edges) (remaining : Nat) :
    (spend parts remaining).1 = true ↔ totalGap parts ≤ remaining := by
  induction parts generalizing remaining with
  | nil => simp [spend,totalGap]
  | cons g tail ih =>
    have price := capped_price_value (minimum_cost_exact g) (componentLimit g remaining)
    by_cases yes : gap g ≤ remaining
    · rw [ite_eq_left ((component_limit_exact g remaining).mpr yes)] at price
      simp only [spend,price,gap,ih,totalGap,List.map_cons,List.sum_cons]
      unfold gap at yes
      omega
    · rw [ite_eq_right (fun h => yes ((component_limit_exact g remaining).mp h))] at price
      simp only [spend,price,Bool.false_eq_true,totalGap,List.map_cons,List.sum_cons,false_iff]
      omega

def componentTreeBound (parts : List Edges) : Nat := (parts.map fun g => Nat.fib (gap g+4)).sum

theorem spend_tree_bound (parts : List Edges) (remaining : Nat) : (spend parts remaining).2 ≤ componentTreeBound parts := by
  induction parts generalizing remaining with
  | nil => simp [spend,componentTreeBound]
  | cons g tail ih =>
    let found := cappedPrice g (componentLimit g remaining)
    have charged := capped_price_tree_bound g (componentLimit g remaining)
    cases response : found.1 with
    | none =>
      change (spend (g::tail) remaining).2 ≤ _
      simp only [spend,← show found = cappedPrice g (componentLimit g remaining) from rfl,response,
        componentTreeBound,List.map_cons,List.sum_cons]
      exact charged.trans (Nat.le_add_right _ _)
    | some price =>
      simp only [spend,← show found = cappedPrice g (componentLimit g remaining) from rfl,response,
        componentTreeBound,List.map_cons,List.sum_cons]
      exact Nat.add_le_add charged (ih _)

def solveFactoredMeasured (q : SearchQuery) : SearchResult :=
  let parts := Components.split q.1
  let lower := totalRelaxation parts
  if lower ≤ 2*q.2 then spend parts (2*q.2-lower) else (false,0)

def solveFactored (q : SearchQuery) : Bool := (solveFactoredMeasured q).1

theorem solve_factored_exact (q : SearchQuery) : solveFactored q = true ↔ Tie.FixedPoint.within q := by
  let p := Components.split q.1
  let low := totalRelaxation p
  have add := total_gap_add p
  have best := split_minimum_exact q.1
  change solveFactored q = true ↔ Tie.FixedPoint.within (q.1,q.2)
  rw [Pendant.within_cost best]
  change (if low ≤ 2*q.2 then spend p (2*q.2-low) else (false,0)).1 = true ↔ (p.map minimumCost).sum ≤ q.2
  by_cases enough : low ≤ 2*q.2
  · rw [ite_eq_left enough,spend_exact]
    change low+totalGap p = 2*(p.map minimumCost).sum at add
    omega
  · rw [ite_eq_right enough]
    simp only [Bool.false_eq_true,false_iff]
    change low+totalGap p = 2*(p.map minimumCost).sum at add
    omega

theorem solve_factored_tree_bound (q : SearchQuery) :
    (solveFactoredMeasured q).2 ≤ componentTreeBound (Components.split q.1) := by
  by_cases fits : totalRelaxation (Components.split q.1) ≤ 2*q.2
  · simpa only [solveFactoredMeasured,ite_eq_left fits] using
      spend_tree_bound (Components.split q.1) (2*q.2-totalRelaxation (Components.split q.1))
  · simp [solveFactoredMeasured,fits]

theorem component_tree_bound_at_most (parts : List Edges) (d : Nat) (localBound : ∀ g ∈ parts, gap g ≤ d) :
    componentTreeBound parts ≤ parts.length*Nat.fib (d+4) := by
  induction parts with
  | nil => simp [componentTreeBound]
  | cons g tail ih =>
    have head := Nat.fib_mono (Nat.add_le_add_right (localBound g (by simp)) 4)
    have rest := ih (fun h used => localBound h (List.mem_cons_of_mem _ used))
    simpa [componentTreeBound,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add head rest

def solveFactoredVertexCover (q : VertexCoverInstance) : Bool :=
  decide (q.k ≤ q.graph.vertices.toFinset.card) && solveFactored (Tie.FixedPoint.clean q.graph,q.k)

theorem solve_factored_vertex_cover_exact (q : VertexCoverInstance) :
    solveFactoredVertexCover q = true ↔ q ∈ VertexCover := by
  rw [solveFactoredVertexCover,Bool.and_eq_true,decide_eq_true_eq,solve_factored_exact]
  exact (Tie.FixedPoint.source_exact q).symm

def solveFactoredSAT (f : CNF Nat) : Bool :=
  solveFactoredVertexCover (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem solve_factored_sat_exact (f : CNF Nat) : solveFactoredSAT f = true ↔ f.Satisfiable := by
  exact (solve_factored_vertex_cover_exact _).trans ((IndependentSet.toVertexCover_mem_iff _).trans
    (SAT.toIndependentSet_mem_iff _))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch
