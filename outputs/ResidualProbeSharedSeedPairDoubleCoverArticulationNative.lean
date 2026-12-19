import ResidualProbeSharedSeedPairDoubleCoverArticulation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation

open Pivot (drop neighbors)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Ps := encList Es
private abbrev Q := encPair Es N
private abbrev D := encPair Es Ns
private abbrev F := encPair D N
private abbrev T := encPair Q Ns
private abbrev O := encOption Q

def splitsAt (g : Edges) (v : Nat) : Bool :=
  decide (2 ≤ (Components.split (drop g [v])).length)

def findCut (g : Edges) : Option Nat := (vertices g).find? (splitsAt g)

theorem find_cut_some {g : Edges} {v : Nat} (cut : findCut g = some v) :
    v ∈ vertices g ∧ 2 ≤ (Components.split (drop g [v])).length := by
  have first := List.mem_of_find?_eq_some cut
  have suitable := List.find?_some cut
  exact ⟨first,of_decide_eq_true suitable⟩

theorem find_cut_none (g : Edges) :
    findCut g = none ↔ ∀ v ∈ vertices g, (Components.split (drop g [v])).length < 2 := by
  simp [findCut,splitsAt,List.find?_eq_none]

private theorem delete_root_poly : ComputableInPolyTime (fun p : Edges × Nat => drop p.1 [p.2]) Q Es :=
  Components.drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const ([] : List Nat))))

theorem find_cut_poly : ComputableInPolyTime findCut Es (encOption N) := by
  let count := (length_list Es).comp (Components.split_poly.comp delete_root_poly)
  exact findWithInput (test := splitsAt) vertices_poly (unary_le' (const (encOut := U) 2) count)

theorem root_forest_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × Nat => initialForest (drop p.1.1 [p.1.2],p.2))
    (encPair Q N) (encOption (encPair Ps N)) :=
  initial_forest_poly.comp ((delete_root_poly.comp (fst Q N)).prod (snd Q N))

theorem all_active_poly : ComputableInPolyTime (fun p : Edges × List Nat => allActive p.1 p.2) D B :=
  allWithInput (test := fun (p : Edges × List Nat) x => (vertices p.1).contains x)
    (snd Es Ns) (contains (vertices_poly.comp (fst D N).fst') (snd D N))

theorem local_pins_poly : ComputableInPolyTime (fun p : Edges × List Nat => localPins p.1 p.2) D Ns :=
  filterWithInput (test := fun (p : Edges × List Nat) x => (vertices p.1).contains x)
    (snd Es Ns) (contains (vertices_poly.comp (fst D N).fst') (snd D N))

theorem priced_total_poly : ComputableInPolyTime pricedTotal (encList Q) N :=
  binary_sum.comp (map (snd Es N))

def requiredQuery (p : (Edges × List Nat) × Nat) : Option SearchQuery :=
  if p.1.2.length ≤ p.2 ∧ paidRelaxation p.1.1 p.1.2 ≤ 2*p.2 then
    some (drop p.1.1 p.1.2,p.2-p.1.2.length)
  else none

theorem required_query_poly : ComputableInPolyTime requiredQuery F O := by
  let work := fst D N
  let budget := snd D N
  let force := unary_to_binary.comp ((length_list N).comp work.snd')
  let lower := unary_to_binary.comp (paid_relaxation_poly.comp work)
  let graph := Components.drop_poly.comp work
  let twice := binary_add' budget budget
  let feasible := bool_and' (binary_le' force budget) (binary_le' lower twice)
  let reduced := (optionSome Q).comp (graph.prod (binary_sub' budget force))
  exact (feasible.ite reduced (const none)).of_enc_eq (fun p => by
    simp [requiredQuery,Function.comp_def,Nat.two_mul,Bool.and_eq_true])

def planTie (p : (Edges × Nat) × List Nat) : Bool × Option SearchQuery :=
  let pins := localPins p.1.1 p.2
  if pins.isEmpty then (true,none) else (false,requiredQuery ((p.1.1,pins),p.1.2))

theorem plan_tie_poly : ComputableInPolyTime planTie T (encPair B O) := by
  let graph := (fst Q Ns).fst'
  let cost := (fst Q Ns).snd'
  let pins := local_pins_poly.comp (graph.prod (snd Q Ns))
  let empty := (listIsEmpty' N).comp pins
  let query := required_query_poly.comp ((graph.prod pins).prod cost)
  exact empty.ite (const (true,none)) ((const false).prod query)

theorem check_tie_uses_plan (pins : List Nat) (p : Edges × Nat) :
    checkTie pins p = (planTie (p,pins)).2.elim ((planTie (p,pins)).1,0) solveMeasured := by
  by_cases empty : (localPins p.1 pins).isEmpty = true
  · simp [planTie,checkTie,empty]
  · by_cases enough : (localPins p.1 pins).length ≤ p.2 ∧ paidRelaxation p.1 (localPins p.1 pins) ≤ 2*p.2 <;>
      simp [planTie,checkTie,empty,requiredQuery,tieProbe,enough]

def solveArticulatedMeasured (q : SearchQuery) : SearchResult :=
  (findCut q.1).elim (solveFactoredMeasured q) (fun v => atRoot q.1 v q.2)

def solveArticulated (q : SearchQuery) : Bool := (solveArticulatedMeasured q).1

theorem solve_articulated_exact (q : SearchQuery) :
    solveArticulated q = true ↔ Tie.FixedPoint.within q := by
  unfold solveArticulated solveArticulatedMeasured
  cases cut : findCut q.1 with
  | none => exact solve_factored_exact q
  | some v => exact at_root_exact q.1 v q.2 (find_cut_some cut).1

theorem solve_articulated_cut_nodes {q : SearchQuery} {v : Nat} (cut : findCut q.1 = some v) :
    (solveArticulatedMeasured q).2 ≤
      budgetTreeBound (Components.split (drop q.1 [v])) (slack (drop q.1 [v],q.2))+
        tieTreeBound (Components.split (drop q.1 [v])) := by
  simpa only [solveArticulatedMeasured,cut,Option.elim] using at_root_nodes q.1 v q.2

def solveArticulatedSAT (f : CNF Nat) : Bool :=
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  decide (q.k ≤ q.graph.vertices.toFinset.card) && solveArticulated (Tie.FixedPoint.clean q.graph,q.k)

theorem solve_articulated_sat_exact (f : CNF Nat) : solveArticulatedSAT f = true ↔ f.Satisfiable := by
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  change (decide (q.k ≤ q.graph.vertices.toFinset.card) && solveArticulated (Tie.FixedPoint.clean q.graph,q.k)) =
    true ↔ f.Satisfiable
  rw [Bool.and_eq_true,decide_eq_true_eq,solve_articulated_exact,← Tie.FixedPoint.source_exact q]
  exact (IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation
