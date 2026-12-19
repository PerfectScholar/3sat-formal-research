import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortManyRun

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge)
open ColourApexFold.TwoPortProjection (Proposal interior exterior interior_poly exterior_poly)
open ColourApexFold.TwoPortProjection.Discovery (Cut frame_poly pairs_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 17000
set_option maxHeartbeats 3300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev Q := encPair H E
private abbrev J := encPair H (encPair E B)
private abbrev Parts := encPair E (encList H)
private abbrev L := encPair Parts B
private abbrev C := encCNF
private abbrev A := encOption N
private abbrev D := encOption B
private abbrev As := encList A
private abbrev K := encPair A A

theorem pieces_poly : ComputableInPolyTime pieces Q Vs :=
  ColourApexFold.TilePartialScan.parts_poly.comp frame_poly

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Nat)) Vs V := by
  simpa only [List.flatMap_id'] using (CanonicalResidual.NAE.listFlatMap_poly (id' (encIn := V)))

theorem parts_to_count_poly : ComputableInPolyTime partsToCount Q (encList H) := by
  let f := encPair Q Vs
  let q := fst Q Vs
  let lists := snd Q Vs
  let cut := fst f V
  let vertices := snd f V
  let localGraph := interior_poly.comp (cut.fst'.fst'.prod (cut.fst'.snd'.prod vertices))
  let localList := mapWithInput
    (f := fun (p : Cut × List (List Nat)) r => interior p.1.1 p.1.2 r)
    lists localGraph
  let center := exterior_poly.comp (q.fst'.prod (q.snd'.prod (flatten_poly.comp lists)))
  exact (cons' center localList).comp ((id' (encIn := Q)).prod pieces_poly)

theorem product_report_poly : ComputableInPolyTime productReport As A := by
  let x := snd As A
  let zero := anyWithInput (test := fun (_ : List (Option Nat)) a => a == some 0)
    (id' (encIn := As)) (beq x (const (encOut := A) (some 0)))
  let complete := allWithInput (test := fun (_ : List (Option Nat)) a => a.isSome)
    (id' (encIn := As)) (optionIsSome x)
  let values := map (optionGetDWithInput (id' (encIn := A)) (const (encOut := N) 0))
  let finish := (optionSome N).comp (binary_prod.comp values)
  exact zero.ite (const (encOut := A) (some 0)) (complete.ite finish (const (encOut := A) none))

private theorem reports_on_poly {localCount : Counter} (time : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime
      (fun p : (Edge × List ColourGraph) × Bool => reportsOn localCount p.1.1 p.1.2 p.2) L A := by
  let p := fst L H
  let g := snd L H
  let item := g.prod (p.fst'.fst'.prod p.snd')
  exact product_report_poly.comp (mapWithInput
    (f := fun p g => localCount (g,p.1.1,p.2)) (fst Parts B).snd' (time.comp item))

private theorem both_reports_poly {localCount : Counter} (time : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (bothReports localCount) Q K := by
  let input := (snd H E).prod parts_to_count_poly
  let same := (reports_on_poly time).comp ((id' (encIn := Parts)).prod (const (encOut := B) true))
  let different := (reports_on_poly time).comp ((id' (encIn := Parts)).prod (const (encOut := B) false))
  exact (same.prod different).comp input

private theorem weighted_total_poly : ComputableInPolyTime weightedTotal K A := by
  let l := fst A A
  let r := snd A A
  let all := bool_and' (optionIsSome l) (optionIsSome r)
  let zero := const (encIn := K) (encOut := N) 0
  let weightedLeft := binary_mul' (const (encOut := N) 3) (optionGetDWithInput l zero)
  let weightedRight := binary_mul' (const (encOut := N) 6) (optionGetDWithInput r zero)
  exact all.ite ((optionSome N).comp (binary_add' weightedLeft weightedRight)) (const none)

private theorem decide_phases_poly : ComputableInPolyTime decidePhases K D := by
  let l := fst A A
  let r := snd A A
  let all := bool_and' (optionIsSome l) (optionIsSome r)
  let zero := const (encIn := K) (encOut := N) 0
  let posLeft := binary_lt' zero (optionGetDWithInput l zero)
  let posRight := binary_lt' zero (optionGetDWithInput r zero)
  let any := bool_or' posLeft posRight
  exact any.ite (const (encOut := D) (some true))
    (all.ite (const (encOut := D) (some false)) (const (encOut := D) none))

theorem count_graph_many_poly {localCount : Counter} (time : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (countGraphMany localCount) H A :=
  findSome_poly (offer := fun g e => countPair localCount (g,e)) pairs_poly
    (weighted_total_poly.comp (both_reports_poly time))

theorem solve_graph_many_poly {localCount : Counter} (time : ComputableInPolyTime localCount J A) :
    ComputableInPolyTime (solveGraphMany localCount) H D :=
  findSome_poly (offer := fun g e => solvePair localCount (g,e)) pairs_poly
    (decide_phases_poly.comp (both_reports_poly time))

theorem count_many_cnf_poly (localCap : Nat) : ComputableInPolyTime (countManyCNF localCap) C A :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => countGraphMany (boundedCount localCap) g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := A) none)
    ((count_graph_many_poly (bounded_count_poly localCap)).comp (snd C H))).of_enc_eq (fun f => by
      unfold countManyCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

theorem solve_many_cnf_poly (localCap : Nat) : ComputableInPolyTime (solveManyCNF localCap) C D :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraphMany (boundedCount localCap) g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := D) none)
    ((solve_graph_many_poly (bounded_count_poly localCap)).comp (snd C H))).of_enc_eq (fun f => by
      unfold solveManyCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair
