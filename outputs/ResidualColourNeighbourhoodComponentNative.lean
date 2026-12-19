import ResidualColourNeighbourhoodComponentRun
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative
import ResidualColourApexFoldNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (induce_poly)
open ColourApexFold.OnePortPeel (frame available)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18500
set_option maxHeartbeats 970000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev V := encList N
private abbrev R := encList V
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev Port := encOption N
private abbrev Q := encPair H Port
private abbrev S := encPair B H
private abbrev O := encOption B
private abbrev ChoiceGraph := encOption H
private abbrev Table := GuardImplicationTable.encRows
private abbrev RegionInput := encPair V Table

private theorem ports_poly : ComputableInPolyTime ports H (encList Port) :=
  cons' (const (encOut := Port) none) ((map (optionSome N)).comp ((AutarkyProfile.dedup_poly N).comp (fst V L)))

private theorem frame_poly : ComputableInPolyTime (fun p : ColourGraph × Option Nat => frame p.1 p.2) Q H := by
  let p := fst Q N
  let portOfName := (optionSome N).comp (snd Q N)
  let valid := bool_not.comp (beq p.snd' portOfName)
  have names : ComputableInPolyTime (fun p : ColourGraph × Option Nat => available p.1 p.2) Q V :=
    filterWithInput (test := fun (p : ColourGraph × Option Nat) v => p.2 != some v)
      ((AutarkyProfile.dedup_poly N).comp (fst H Port).fst') valid
  exact induce_poly.comp ((fst H Port).prod names)

attribute [local irreducible] Batch.routes GuardImplicationTable.path

private theorem read_region_poly : ComputableInPolyTime
    (fun p : (List Nat × GuardImplicationTable.Rows) × Nat => readRegion p.1.1 p.1.2 p.2)
    (encPair RegionInput N) V := by
  let request := encPair RegionInput N
  let q := fst request N
  let u := snd request N
  let reach := GuardImplicationTable.path_poly.comp (q.fst'.snd'.prod
    ((q.snd'.prod (const (encOut := B) true)).prod (u.prod (const (encOut := B) true))))
  exact filterWithInput (test := fun (p : (List Nat × GuardImplicationTable.Rows) × Nat) u =>
    GuardImplicationTable.path p.1.2 (p.2,true) (u,true)) (fst RegionInput N).fst' reach

private theorem table_poly : ComputableInPolyTime Batch.routes L Table :=
  (snd V Table).comp Batch.components_poly

theorem regions_poly : ComputableInPolyTime regions H R := by
  let state := (fst V L).prod (table_poly.comp (snd V L))
  let parts := mapWithInput (f := fun (p : List Nat × GuardImplicationTable.Rows) v => readRegion p.1 p.2 v)
    (fst V Table) read_region_poly
  exact ((AutarkyProfile.dedup_poly V).comp parts).comp state

private theorem border_poly : ComputableInPolyTime
    (fun p : (ColourGraph × Option Nat) × List Nat => border p.1.1 p.1.2 p.2) (encPair Q V) V := by
  let p := fst (encPair Q V) N
  let v := snd (encPair Q V) N
  let atPort := beq p.fst'.snd' ((optionSome N).comp v)
  let within := contains p.snd' v
  exact filterWithInput (test := fun (p : (ColourGraph × Option Nat) × List Nat) v =>
    p.1.2 == some v || p.2.contains v) (fst Q V).fst'.fst' (bool_or' atPort within)

private theorem piece_poly : ComputableInPolyTime
    (fun p : (ColourGraph × Option Nat) × List Nat => piece p.1.1 p.1.2 p.2) (encPair Q V) H :=
  induce_poly.comp ((fst Q V).fst'.prod border_poly)

private theorem pending_regions_poly : ComputableInPolyTime
    (fun p : (ColourGraph × Option Nat) × List (List Nat) => pendingRegions p.1.1 p.1.2 p.2) (encPair Q R) R := by
  let x := fst (encPair Q R) V
  let part := snd (encPair Q R) V
  let localGraph := piece_poly.comp (x.fst'.prod part)
  exact filterWithInput (test := fun (p : (ColourGraph × Option Nat) × List (List Nat)) r =>
    !NeighbourhoodThird.guard (piece p.1.1 p.1.2 r)) (snd Q R)
    (bool_not.comp (NeighbourhoodThird.guard_poly.comp localGraph))

theorem trim_poly : ComputableInPolyTime (fun p : ColourGraph × Option Nat => trim p.1 p.2) Q H := by
  let regionsOf := regions_poly.comp frame_poly
  let remaining := pending_regions_poly.comp ((id' (encIn := Q)).prod regionsOf)
  exact piece_poly.comp ((id' (encIn := Q)).prod ((flatten N).comp remaining))

private theorem try_port_poly : ComputableInPolyTime (fun p : ColourGraph × Option Nat => tryPort p.1 p.2) Q ChoiceGraph := by
  let length := (length_list N).comp (fst V L)
  let before := fst H H
  let after := snd H H
  let less := unary_lt' (length.comp after) (length.comp before)
  let keep := (optionSome H).comp after
  exact ((less.ite keep (const none)).comp ((fst H Port).prod trim_poly)).of_enc_eq
    (fun p => by simp [tryPort])

theorem locate_poly : ComputableInPolyTime locate H ChoiceGraph :=
  findSome_poly (offer := fun (g : ColourGraph) p => tryPort g p) ports_poly try_port_poly

private theorem tick_poly : ComputableInPolyTime tick S S := by
  let keep := (const (encOut := B) true).prod (snd B H)
  let next := (const (encOut := B) false).prod (snd S H)
  let update := optionElimWithInput (body := fun (_ : State) h => (false,h))
    (locate_poly.comp (snd B H)) keep next
  exact (fst B H).ite (id' (encIn := S)) update

theorem run_poly : ComputableInPolyTime run H H := by
  let start := (const (encOut := B) false).prod (id' (encIn := H))
  let bound := (const (encOut := B) true).prod (id' (encIn := H))
  let counter : ComputableInPolyTime fuel H U :=
    unary_add' ((length_list N).comp (fst V L)) (const (encOut := U) 1)
  let update := tick_poly.comp (snd H S)
  have size (g : ColourGraph) (i : Nat) : (S (rounds g i)).length ≤ (S (true,g)).length := by
    have properties := rounds_valid g i
    have ns := length_encList_sublist N properties.names
    have es := length_encList_sublist E properties.edges
    change (V (rounds g i).2.1).length ≤ (V g.1).length at ns
    change (L (rounds g i).2.2).length ≤ (L g.2).length at es
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega
  have replay := iterateWith (step := fun (_ : ColourGraph) s => tick s) (id' (encIn := H))
    counter start update bound.polyBounded_length (fun g i _ => size g i)
  exact (snd B H).comp replay

private theorem solve_reduced_poly (cap : Nat) : ComputableInPolyTime (solveReduced cap) H O :=
  ((listIsEmpty' E).comp (snd V L)).ite (const (some true)) (NeighbourhoodThird.solve_graph_poly cap)

private theorem from_reduction_poly (cap : Nat) :
    ComputableInPolyTime (fun p : ColourGraph × ColourGraph => fromReduction cap p.1 p.2) (encPair H H) O := by
  let len := (length_list N).comp (fst V L)
  let original := (Saturation.solve_graph_poly cap).comp (fst H H)
  let reduced := (solve_reduced_poly cap).comp (snd H H)
  let onReduced := optionElimWithInput (body := fun (_ : ColourGraph × ColourGraph) b => some b)
    reduced original ((optionSome B).comp (snd (encPair H H) B))
  let smaller := unary_lt' (len.comp (snd H H)) (len.comp (fst H H))
  refine (smaller.ite onReduced original).of_enc_eq ?_
  intro p
  unfold fromReduction
  by_cases small : p.2.1.length < p.1.1.length
  · cases read : solveReduced cap p.2 <;> simp [small,read]
  · simp [small]

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  NeighbourhoodThird.guard_poly.ite (const (some true)) ((from_reduction_poly cap).comp ((id' (encIn := H)).prod run_poly))

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq
    (fun f => by unfold solveCNF; simp only [Function.comp_apply]; cases readColourGraph (paritySource f) <;> rfl)

private def complete (cap : Nat) (fallback : CNF Nat → Bool) (f : CNF Nat) : Bool :=
  match solveCNF cap f with
  | none => fallback f
  | some decided => decided

theorem P_eq_NP_if_decides_remaining (cap : Nat) (fallback : CNF Nat → Bool)
    (time : ComputableInPolyTime fallback C B)
    (exact : ∀ f, RawClosedDefectInput f → solveCNF cap f = none → (fallback f = true ↔ f.Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_raw_closed_defect_solver (complete cap fallback) _ _ enc
  · refine (optionElimWithInput (body := fun (_ : CNF Nat) b => b) (solve_cnf_poly cap) time (snd C B)).of_enc_eq ?_
    intro f
    unfold complete
    cases solveCNF cap f <;> rfl
  · intro f legal
    cases decided : solveCNF cap f with
    | none => simpa [complete,decided] using exact f legal decided
    | some b => simpa [complete,decided] using solve_cnf_exact cap decided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent
