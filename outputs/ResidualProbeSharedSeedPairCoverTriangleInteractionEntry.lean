import ResidualProbeSharedSeedPairCoverTriangleInteractionStructure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

open CutPrices (solveTwoCutMeasured solveTwoCut solve_two_cut_exact)
open Cslib.Logic.PL Cslib.Complexity

def readAt (g : Edges) (i : Nat) : Wire :=
  let a := g.getD (6*i+3) (0,0)
  let b := g.getD (6*i+5) (0,0)
  (b.2%4 == 3,(a.1/4,b.1/4))

def readGraph (g : Edges) : List Wire :=
  (List.range (g.length/6)).map (readAt g)

private theorem read_head (i : Nat) (w : Wire) (rest : Edges) :
    readAt (block i w++rest) 0 = w := by
  obtain ⟨hot,u,v⟩ := w
  cases hot <;> simp [readAt,block,triangle,home,slot,List.getD_eq_getElem?_getD]

private theorem read_next (i j : Nat) (w : Wire) (rest : Edges) :
    readAt (block i w++rest) (j+1) = readAt rest j := by
  have size : (block i w).length = 6 := rfl
  unfold readAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [size]; omega),List.getElem?_append_right (by rw [size]; omega)]
  simp only [size]
  rw [show 6*(j+1)+3-6 = 6*j+3 by omega,show 6*(j+1)+5-6 = 6*j+5 by omega]

theorem read_graph_from (i : Nat) (ws : List Wire) : readGraph (graphFrom i ws) = ws := by
  have each (j : Nat) (rs : List Wire) :
      (List.range rs.length).map (readAt (graphFrom j rs)) = rs := by
    induction rs generalizing j with
    | nil => rfl
    | cons w tail ih =>
      simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,graph_cons,
        read_head,Function.comp_def,Nat.succ_eq_add_one,read_next,ih]
  rw [readGraph,graph_length,show 6*ws.length/6 = ws.length by omega]
  exact each i ws

def recognizes (g : Edges) : Bool := graphFrom 0 (readGraph g) == g

theorem recognizes_exact (g : Edges) : recognizes g = true ↔ ∃ ws, g = graphFrom 0 ws := by
  constructor
  · intro seen
    have same : graphFrom 0 (readGraph g) = g := by simpa [recognizes] using seen
    exact ⟨readGraph g,same.symm⟩
  · rintro ⟨ws,rfl⟩
    simp [recognizes,read_graph_from]

theorem recognized_partition {g : Edges} (seen : recognizes g = true) :
    let ws := readGraph g
    let parts := triangleParts 0 ws
    (∀ e ∈ g, e.1 ∉ boundary ws ∨ e.2 ∉ boundary ws) ∧
    Pivot.drop g (boundary ws) = parts.flatten ∧
    parts.Pairwise (fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset) ∧
    ∀ p ∈ parts, minimumCost p = 2 ∧ relaxation p = 3 ∧ gap p = 1 := by
  obtain ⟨ws,rfl⟩ := (recognizes_exact g).mp seen
  simp only [read_graph_from]
  refine ⟨boundary_independent 0 ws,delete_boundary 0 ws,triangle_parts_disjoint 0 ws,?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := parts_all_triangles 0 ws p hp
  exact ⟨triangle_integer_price j,triangle_doubled_price j,triangle_gap_one j⟩

def quotient (ws : List Wire) (k : Nat) : SearchQuery :=
  if 2*ws.length ≤ k then (core ws,k-2*ws.length) else ([(0,1)],0)

private theorem one_edge_zero :
    ¬ Tie.FixedPoint.within (([(0,1)] : Edges),0) := by
  rintro ⟨s,hit,cap⟩
  have empty : s = ∅ := Finset.card_eq_zero.mp (by dsimp only at cap; omega)
  subst s
  have impossible := hit (0,1) (by simp)
  simp at impossible

theorem quotient_exact (ws : List Wire) (k : Nat) :
    Tie.FixedPoint.within (quotient ws k) ↔ Tie.FixedPoint.within (graphFrom 0 ws,k) := by
  by_cases afford : 2*ws.length ≤ k
  · rw [quotient,ite_eq_left afford]
    have paid : k-2*ws.length+2*ws.length = k := by omega
    simpa only [paid] using (graph_budget_exact 0 ws (k-2*ws.length)).symm
  · rw [quotient,ite_eq_right afford]
    constructor
    · exact fun h => (one_edge_zero h).elim
    · rintro ⟨s,hit,bound⟩
      obtain ⟨t,_,_,cost⟩ := repair_cover hit
      exact (afford (by dsimp only at bound; omega)).elim

def compile (q : SearchQuery) : Option SearchQuery :=
  let ws := readGraph q.1
  if graphFrom 0 ws == q.1 then some (quotient ws q.2) else none

theorem compile_domain (q : SearchQuery) : (compile q).isSome = recognizes q.1 := by
  change (if recognizes q.1 then some (quotient (readGraph q.1) q.2) else none).isSome = recognizes q.1
  cases recognizes q.1 <;> rfl

theorem compile_exact {q p : SearchQuery} (found : compile q = some p) :
    Tie.FixedPoint.within p ↔ Tie.FixedPoint.within q := by
  let ws := readGraph q.1
  have check : (graphFrom 0 ws == q.1) = true := by
    by_contra missing
    simp [compile,← show ws = readGraph q.1 from rfl,missing] at found
  have same : graphFrom 0 ws = q.1 := by simpa using check
  have value : p = quotient ws q.2 := by
    simpa only [compile,← show ws = readGraph q.1 from rfl,check,ite_true,Option.some.injEq,eq_comm] using found
  rw [value,quotient_exact,same]

theorem compile_graph (ws : List Wire) (k : Nat) :
    compile (graphFrom 0 ws,k) = some (quotient ws k) := by
  simp [compile,read_graph_from]

def bipartiteAnswer (q : SearchQuery) : Option Bool :=
  (pairMinimum q.1).map fun cost => decide (cost ≤ q.2)

theorem bipartite_answer_exact {q : SearchQuery} {b : Bool} (found : bipartiteAnswer q = some b) :
    b = true ↔ Tie.FixedPoint.within q := by
  obtain ⟨n,price,answer⟩ := Option.map_eq_some_iff.mp found
  rw [← answer,decide_eq_true_eq]
  exact (Pendant.within_cost (pair_minimum_exact price) _).symm

theorem bipartite_answer_domain (q : SearchQuery) : (bipartiteAnswer q).isSome = true ↔ Bipartite q.1 := by
  cases got : pairMinimum q.1 with
  | none => simp [bipartiteAnswer,got,(pair_minimum_none q.1).mp got]
  | some n =>
    have bi : Bipartite q.1 := by
      by_contra impossible
      have empty := (pair_minimum_none q.1).mpr impossible
      rw [got] at empty
      contradiction
    simp [bipartiteAnswer,got,bi]

def solveBipartite (q : SearchQuery) : Option Bool := (compile q).bind bipartiteAnswer

theorem solve_bipartite_exact {q : SearchQuery} {b : Bool} (found : solveBipartite q = some b) :
    b = true ↔ Tie.FixedPoint.within q := by
  obtain ⟨p,quote,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (bipartite_answer_exact answer).trans (compile_exact quote)

theorem solve_bipartite_graph (ws : List Wire) (k : Nat) :
    (solveBipartite (graphFrom 0 ws,k)).isSome = true ↔ Bipartite (quotient ws k).1 := by
  rw [solveBipartite,compile_graph,Option.bind_some,bipartite_answer_domain]

def solveCompressedMeasured (q : SearchQuery) : SearchResult :=
  solveTwoCutMeasured ((compile q).getD q)

def solveCompressed (q : SearchQuery) : Bool := (solveCompressedMeasured q).1

theorem solve_compressed_exact (q : SearchQuery) : solveCompressed q = true ↔ Tie.FixedPoint.within q := by
  change solveTwoCut ((compile q).getD q) = true ↔ _
  rw [solve_two_cut_exact]
  cases found : compile q with
  | none => rfl
  | some p => exact compile_exact found

def solveCompressedSAT (f : CNF Nat) : Bool :=
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  decide (q.k ≤ q.graph.vertices.toFinset.card) && solveCompressed (Tie.FixedPoint.clean q.graph,q.k)

theorem solve_compressed_sat_exact (f : CNF Nat) : solveCompressedSAT f = true ↔ f.Satisfiable := by
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  change (decide (q.k ≤ q.graph.vertices.toFinset.card) && solveCompressed (Tie.FixedPoint.clean q.graph,q.k)) =
    true ↔ f.Satisfiable
  rw [Bool.and_eq_true,decide_eq_true_eq,solve_compressed_exact,← Tie.FixedPoint.source_exact q]
  exact (IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction
