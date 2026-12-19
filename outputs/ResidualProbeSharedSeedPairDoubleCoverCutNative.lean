import ResidualProbeSharedSeedPairDoubleCoverCutEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Pivot (drop)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev G := encPair Es (encPair Ns Ns)
private abbrev X := encPair G N
private abbrev P := encPair Ns N
private abbrev O := encOption P
private abbrev PhaseIn := encPair (encPair (encPair Es Es) (encPair Ns Ns)) N
private abbrev CutIn := encPair (encPair Es Es) (encPair E N)

theorem demand_poly :
    ComputableInPolyTime (fun p : Edges × (List Nat × List Nat) => demand p.1 p.2.1 p.2.2) G Ns := by
  let data := (fst X N).fst'
  let x := (fst X N).snd'
  let v := snd X N
  let omitted := bool_not.comp (contains data.snd'.snd' v)
  let adjacent_to := bool_or' (contains data.fst' (v.prod x)) (contains data.fst' (x.prod v))
  let asks := anyWithInput
    (test := fun (q : (Edges × (List Nat × List Nat)) × Nat) v => !q.1.2.2.contains v && adjacent q.1.1 v q.2)
    (fst G N).snd'.fst' (bool_and' omitted adjacent_to)
  let outside := bool_not.comp (contains (fst G N).snd'.fst' (snd G N))
  exact filterWithInput
    (test := fun (q : Edges × (List Nat × List Nat)) x =>
      !q.2.1.contains x && q.2.1.any (fun v => !q.2.2.contains v && adjacent q.1 v x))
    (vertices_poly.comp (fst Es (encPair Ns Ns))) (bool_and' outside asks)

theorem internal_ok_poly :
    ComputableInPolyTime (fun p : Edges × (List Nat × List Nat) => internalOK p.1 p.2.1 p.2.2) G B := by
  let boundary := (fst G E).snd'.fst'
  let chosen := (fst G E).snd'.snd'
  let row := snd G E
  let both := bool_and' (contains boundary row.fst') (contains boundary row.snd')
  let hit := bool_or' (bool_or' (bool_not.comp both) (contains chosen row.fst')) (contains chosen row.snd')
  exact allWithInput
    (test := fun (p : Edges × (List Nat × List Nat)) (e : Nat × Nat) => !(p.2.1.contains e.1 && p.2.1.contains e.2) ||
      p.2.2.contains e.1 || p.2.2.contains e.2)
    (fst Es (encPair Ns Ns)) hit

theorem outside_pins_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => outsidePins p.1 p.2) (encPair Es Ns) Ns :=
  filterWithInput (test := fun (p : Edges × List Nat) x => !(vertices p.1).contains x)
    (snd Es Ns) (bool_not.comp (contains (vertices_poly.comp (fst (encPair Es Ns) N).fst') (snd (encPair Es Ns) N)))

theorem phase_packet_poly : ComputableInPolyTime
    (fun p : ((Edges × Edges) × (List Nat × List Nat)) × Nat =>
      phasePacket p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) PhaseIn O := by
  let inputs := fst (encPair (encPair Es Es) (encPair Ns Ns)) N
  let names := inputs.snd'
  let raw := inputs.fst'.fst'.prod names
  let pins := demand_poly.comp raw
  let detached := outside_pins_poly.comp (inputs.fst'.snd'.prod pins)
  let length := unary_to_binary.comp (length_list N)
  let fee := binary_add' (length.comp names.snd') (length.comp detached)
  let budget := snd (encPair (encPair Es Es) (encPair Ns Ns)) N
  let fit := bool_and' (internal_ok_poly.comp raw) (binary_le' fee budget)
  exact fit.ite ((optionSome P).comp (pins.prod (binary_sub' budget fee))) (const none)

private theorem option_packet_list_poly : ComputableInPolyTime (Option.toList (α := Packet)) O (encList P) :=
  (optionElimWithInput (body := fun (_ : Option Packet) p => [p]) (id' (encIn := O))
    (const (encOut := encList P) []) (cons' (snd O P) (const []))).of_enc_eq (fun p => by cases p <;> rfl)

theorem phase_packets_poly : ComputableInPolyTime
    (fun p : (Edges × Edges) × ((Nat × Nat) × Nat) =>
      phasePackets p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) CutIn (encList P) := by
  let pair := (snd (encPair Es Es) (encPair E N)).fst'
  let left := cons' pair.fst' (const (encOut := Ns) [])
  let right := cons' pair.snd' (const (encOut := Ns) [])
  let both := cons' pair.fst' right
  let choices := cons' both (cons' left (cons' right (const (encOut := encList Ns) [[]])))
  let frame := fst CutIn Ns
  let packet := (frame.fst'.prod (((both.comp frame)).prod (snd CutIn Ns))).prod frame.snd'.snd'
  let one := option_packet_list_poly.comp (phase_packet_poly.comp packet)
  let all := flatMapWithInput
    (f := fun (p : (Edges × Edges) × ((Nat × Nat) × Nat)) s =>
      (phasePacket p.1.1 p.1.2 [p.2.1.1,p.2.1.2] s p.2.2).toList)
    choices one
  exact ((AutarkyProfile.dedup_poly P).comp all).of_enc_eq
    (fun p => by simp [phasePackets,masks,List.filterMap_eq_flatMap_toList])

def cutPairs (g : Edges) : Edges :=
  let names := vertices g
  names.flatMap fun u => names.map fun v => (u,v)

def splitsPair (g : Edges) (p : Nat × Nat) : Bool :=
  decide (p.1 < p.2) && decide (2 ≤ (Components.split (drop g [p.1,p.2])).length)

def findTwoCut (g : Edges) : Option (Nat × Nat) := (cutPairs g).find? (splitsPair g)

theorem two_cut_found {g : Edges} {p : Nat × Nat} (found : findTwoCut g = some p) :
    p.1 ∈ vertices g ∧ p.2 ∈ vertices g ∧ p.1 < p.2 ∧
      2 ≤ (Components.split (drop g [p.1,p.2])).length := by
  have seen : p ∈ cutPairs g := List.mem_of_find?_eq_some found
  have hit : splitsPair g p = true := List.find?_some found
  obtain ⟨u,hu,withU⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp withU
  simpa [splitsPair,hu,hv] using hit

theorem cut_pairs_poly : ComputableInPolyTime cutPairs Es Es := by
  let inner := mapWithInput (f := fun (p : List Nat × Nat) (v : Nat) => (p.2,v)) (fst Ns N)
    ((fst (encPair Ns N) N).snd'.prod (snd (encPair Ns N) N))
  let list := flatMapWithInput (f := fun (ls : List Nat) u => ls.map fun v => (u,v)) id' inner
  exact list.comp vertices_poly

private theorem delete_pair_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => drop p.1 [p.2.1,p.2.2]) (encPair Es E) Es :=
  Components.drop_poly.comp ((fst Es E).prod
    (cons' (snd Es E).fst' (cons' (snd Es E).snd' (const (encOut := Ns) []))))

theorem find_two_cut_poly : ComputableInPolyTime findTwoCut Es (encOption E) := by
  let pair := snd Es E
  let parts := Components.split_poly.comp delete_pair_poly
  let count := (length_list Es).comp parts
  exact findWithInput (test := splitsPair) cut_pairs_poly
    (bool_and' (binary_lt' pair.fst' pair.snd') (unary_le' (const (encOut := U) 2) count))

theorem pair_forest_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × Nat => initialForest (drop p.1.1 [p.1.2.1,p.1.2.2],p.2))
    (encPair (encPair Es E) N) (encOption (encPair (encList Es) N)) :=
  initial_forest_poly.comp ((delete_pair_poly.comp (fst (encPair Es E) N)).prod (snd (encPair Es E) N))

def solveTwoCutMeasured (q : SearchQuery) : SearchResult :=
  match Articulation.findCut q.1 with
  | some v => Articulation.atRoot q.1 v q.2
  | none => (findTwoCut q.1).elim (solveFactoredMeasured q) (fun p => atCut q.1 p.1 p.2 q.2)

def solveTwoCut (q : SearchQuery) : Bool := (solveTwoCutMeasured q).1

theorem solve_two_cut_exact (q : SearchQuery) :
    solveTwoCut q = true ↔ Tie.FixedPoint.within q := by
  unfold solveTwoCut solveTwoCutMeasured
  cases cut : Articulation.findCut q.1 with
  | some v => exact Articulation.at_root_exact _ _ _ (Articulation.find_cut_some cut).1
  | none =>
    cases found : findTwoCut q.1 with
    | none => exact solve_factored_exact q
    | some p => exact at_cut_exact _ (Nat.ne_of_lt (two_cut_found found).2.2.1) _

theorem solve_two_cut_nodes {q : SearchQuery} {p : Nat × Nat}
    (single : Articulation.findCut q.1 = none) (found : findTwoCut q.1 = some p) :
    let h := drop q.1 [p.1,p.2]
    (solveTwoCutMeasured q).2 ≤ budgetTreeBound (Components.split h) (slack (h,q.2))+
      (3*Articulation.tieTreeBound (Components.split h)+extraPeak (Components.split h)) := by
  simpa only [solveTwoCutMeasured,single,found,Option.elim] using at_cut_nodes q.1 p.1 p.2 q.2

def solveTwoCutSAT (f : CNF Nat) : Bool :=
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  decide (q.k ≤ q.graph.vertices.toFinset.card) && solveTwoCut (Tie.FixedPoint.clean q.graph,q.k)

theorem solve_two_cut_sat_exact (f : CNF Nat) : solveTwoCutSAT f = true ↔ f.Satisfiable := by
  let q := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  change (decide (q.k ≤ q.graph.vertices.toFinset.card) && solveTwoCut (Tie.FixedPoint.clean q.graph,q.k)) =
    true ↔ f.Satisfiable
  rw [Bool.and_eq_true,decide_eq_true_eq,solve_two_cut_exact,← Tie.FixedPoint.source_exact q]
  exact (IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
