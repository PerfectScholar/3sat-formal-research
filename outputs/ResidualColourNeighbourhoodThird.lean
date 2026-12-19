import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureSaturationBarrier
import ResidualProbeSharedSeedPairBipartite

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodThird

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge Proper Colourable adjacent adjacent_iff shadows)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (colorRows coloring Bipartite recognizes_bipartite)

set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def outside (es : List Edge) (third : List Nat) : List Edge :=
  es.filter (fun e => !third.contains e.1 && !third.contains e.2)

/-- Assign the set one colour and test the remaining edges for two colours. -/
def acceptsSet (es : List Edge) (third : List Nat) : Bool :=
  if es.all (fun e => !(third.contains e.1 && third.contains e.2)) then
    TwoSAT.solve (coloring (outside es third)) else false

private theorem mem_outside {es : List Edge} {third : List Nat} {e : Edge} :
    e ∈ outside es third ↔ e ∈ es ∧ e.1 ∉ third ∧ e.2 ∉ third := by
  simp [outside,Bool.and_eq_true]

theorem accepts_set_exact (es : List Edge) (third : List Nat) :
    acceptsSet es third = true ↔
      (∀ e ∈ es, ¬ (e.1 ∈ third ∧ e.2 ∈ third)) ∧ Bipartite (outside es third) := by
  simp only [acceptsSet,Bool.ite_false_right,Bool.and_eq_true,decide_eq_true_eq,recognizes_bipartite,
    List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

private def paint (third : List Nat) (side : Nat → Bool) (v : Nat) : Fin 3 :=
  if v ∈ third then 2 else if side v then 1 else 0

private theorem side_separates {a b : Fin 3} (distinct : a ≠ b) (first : a ≠ 2) (second : b ≠ 2) :
    (decide (a = 1) : Bool) ≠ decide (b = 1) := by
  revert a b
  decide

/-- The accepted splits are exactly the third colour classes available in this list. -/
theorem accepts_set_iff_colour_class {g : ColourGraph} (scope : Scoped g) (third : List Nat) :
    acceptsSet g.2 third = true ↔
      ∃ p : Nat → Fin 3, Proper g p ∧ ∀ v ∈ g.1, p v = 2 ↔ v ∈ third := by
  constructor
  · intro accepted
    obtain ⟨independent,side,crosses⟩ := (accepts_set_exact g.2 third).mp accepted
    refine ⟨paint third side,?_,?_⟩
    swap
    · intro v _
      by_cases used : v ∈ third <;> cases hc : side v <;> simp [paint,used,hc]
    have separated (e : Edge) (live : e ∈ g.2) : paint third side e.1 ≠ paint third side e.2 := by
      by_cases left : e.1 ∈ third <;> by_cases right : e.2 ∈ third
      · exact (independent e live ⟨left,right⟩).elim
      · cases hc : side e.2 <;> simp [paint,left,right,hc]
      · cases hc : side e.1 <;> simp [paint,left,right,hc]
      · have diff := crosses e (mem_outside.mpr ⟨live,left,right⟩)
        cases ha : side e.1 <;> cases hb : side e.2 <;> simp_all [paint]
    intro u _ v _ adjacentPair
    rcases adjacent_iff.mp adjacentPair with left | right
    · exact separated (u,v) left
    · exact (separated (v,u) right).symm
  · rintro ⟨p,proper,thirdClass⟩
    have separated (e : Edge) (live : e ∈ g.2) : p e.1 ≠ p e.2 :=
      proper e.1 (scope e live).1 e.2 (scope e live).2 (adjacent_iff.mpr (Or.inl live))
    apply (accepts_set_exact g.2 third).mpr
    constructor
    · intro e live both
      exact separated e live (((thirdClass _ (scope e live).1).mpr both.1).trans
        ((thirdClass _ (scope e live).2).mpr both.2).symm)
    · refine ⟨fun v => decide (p v = 1),?_⟩
      intro e live
      obtain ⟨original,left,right⟩ := mem_outside.mp live
      exact side_separates (separated e original)
        (fun same => left ((thirdClass _ (scope e original).1).mp same))
        (fun same => right ((thirdClass _ (scope e original).2).mp same))

theorem accepts_empty_iff (es : List Edge) : acceptsSet es [] = true ↔ Bipartite es := by
  simpa [outside] using accepts_set_exact es []

def rootCandidates (g : ColourGraph) : List (List Nat) :=
  ((g.1.map (shadows g)).filter (fun vertices => !vertices.isEmpty)).dedup

theorem mem_root_candidates {g : ColourGraph} {third : List Nat} :
    third ∈ rootCandidates g ↔ third ≠ [] ∧ ∃ v ∈ g.1, shadows g v = third := by
  simp [rootCandidates,List.mem_map,and_comm]

theorem candidates_are_distinct_and_bounded (g : ColourGraph) :
    (rootCandidates g).Nodup ∧ (rootCandidates g).length ≤ g.1.length := by
  refine ⟨List.nodup_dedup _,?_⟩
  exact (((List.dedup_sublist _).trans List.filter_sublist).length_le).trans_eq (List.length_map (shadows g))

theorem same_neighbourhood_shares_candidate {g : ColourGraph} {u v : Nat}
    (same : ∀ w ∈ g.1, adjacent g u w = adjacent g v w) : shadows g u = shadows g v :=
  List.filter_congr same

theorem split_query_rows (es : List Edge) (third : List Nat) :
    (coloring (outside es third)).length ≤ 2*es.length := by
  have rows (xs : List Edge) : (coloring xs).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons e tail old =>
      have step : coloring (e::tail) = colorRows e ++ coloring tail := by simp [coloring]
      rw [step,List.length_append,old]
      simp only [colorRows,List.length_cons,List.length_nil]
      omega
  rw [rows]
  exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

def guard (g : ColourGraph) : Bool :=
  if acceptsSet g.2 [] then true else (rootCandidates g).any (acceptsSet g.2)

theorem guard_iff (g : ColourGraph) : guard g = true ↔ Bipartite g.2 ∨
    ∃ v ∈ g.1, acceptsSet g.2 (shadows g v) = true := by
  by_cases first : acceptsSet g.2 [] = true
  · simp [guard,first,(accepts_empty_iff _).mp first]
  · have noBi : ¬ Bipartite g.2 := fun bi => first ((accepts_empty_iff _).mpr bi)
    have skip : guard g = (rootCandidates g).any (acceptsSet g.2) := by simp [guard,first]
    rw [skip,List.any_eq_true,or_iff_right noBi]
    simp only [mem_root_candidates]
    constructor
    · rintro ⟨third,⟨_,v,used,rfl⟩,accepted⟩
      exact ⟨v,used,accepted⟩
    · rintro ⟨v,used,accepted⟩
      exact ⟨shadows g v,⟨fun empty => first (empty ▸ accepted),v,used,rfl⟩,accepted⟩

theorem guard_sound {g : ColourGraph} (scope : Scoped g) (accepted : guard g = true) :
    Colourable g 3 := by
  rcases (guard_iff g).mp accepted with bipartition | ⟨v,_,throughRoot⟩
  · obtain ⟨p,good,_⟩ := (accepts_set_iff_colour_class scope []).mp ((accepts_empty_iff _).mpr bipartition)
    exact ⟨p,good⟩
  · obtain ⟨p,good,_⟩ := (accepts_set_iff_colour_class scope _).mp throughRoot
    exact ⟨p,good⟩

/-- A single third colour candidate cannot remove two odd obstructions that it never meets together. -/
theorem guard_blocked_by_two {g : ColourGraph} {first second : List Edge}
    (inside : first ⊆ g.2) (oddFirst : ¬ Bipartite first) (oddSecond : ¬ Bipartite second)
    (keepsOne : ∀ v ∈ g.1, first ⊆ outside g.2 (shadows g v) ∨ second ⊆ outside g.2 (shadows g v)) :
    guard g = false := by
  have restrict {s t : List Edge} (sub : s ⊆ t) (bi : Bipartite t) : Bipartite s := by
    obtain ⟨side,diff⟩ := bi
    exact ⟨side,fun e used => diff e (sub used)⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (guard_iff g).mp yes with whole | ⟨v,used,accepted⟩
  · exact oddFirst (restrict inside whole)
  have rest := ((accepts_set_exact _ _).mp accepted).2
  exact (keepsOne v used).elim (fun kept => oddFirst (restrict kept rest)) (fun kept => oddSecond (restrict kept rest))

/-- Share the colour-graph read, and try the direct split before any saturation pass. -/
def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  if guard g then some true else Saturation.solveGraph cap g

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (hit : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  by_cases pass : guard g = true
  · have value : true = b := Option.some.inj (by simpa [solveGraph,pass] using hit)
    simp [← value,guard_sound scope pass]
  · exact Saturation.solve_graph_exact cap scope (by simpa [solveGraph,pass] using hit)

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,output⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact cap (read_colour_checked read).2.1 output).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem keeps_prior_cnf (cap : Nat) {f : CNF Nat} {b : Bool}
    (old : Saturation.solveCNF cap f = some b) : solveCNF cap f = some b := by
  obtain ⟨g,read,output⟩ := Option.bind_eq_some_iff.mp old
  have scope := (read_colour_checked read).2.1
  by_cases pass : guard g = true
  · have yes := (Saturation.solve_graph_exact cap scope output).mpr (guard_sound scope pass)
    simp [solveCNF,read,solveGraph,pass,yes]
  · simp [solveCNF,read,solveGraph,pass,output]

theorem undecided_unsat_preserved (cap : Nat) {f : CNF Nat} (negative : ¬ f.Satisfiable)
    (old : Saturation.solveCNF cap f = none) : solveCNF cap f = none := by
  cases read : readColourGraph (paritySource f) with
  | none => simp [solveCNF,read]
  | some g =>
    by_cases pass : guard g = true
    · have hit : solveCNF cap f = some true := by simp [solveCNF,read,solveGraph,pass]
      exact (negative ((solve_cnf_exact cap hit).mp rfl)).elim
    · simpa [solveCNF,Saturation.solveCNF,read,solveGraph,pass] using old

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodThird
