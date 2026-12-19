import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosure

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge)

set_option maxRecDepth 18000
set_option maxHeartbeats 680000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev Ks := encList (encPair B E)
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev OH := encOption H

theorem close_edge_poly :
    ComputableInPolyTime (fun p : ColourGraph × Edge => closeEdge p.1 p.2) (encPair H E) H :=
  (fst H E).fst'.prod (cons' (snd H E) (fst H E).snd')

theorem refutes_edge_poly :
    ComputableInPolyTime (fun p : ColourGraph × Edge => refutesEdge p.1 p.2) (encPair H E) B :=
  bool_not.comp (HornSAT.computableInPolyTime_solve.comp (Joint.finish_poly.comp close_edge_poly))

private theorem eligible_poly :
    ComputableInPolyTime (fun p : ColourGraph × Edge => eligible p.1 p.2) (encPair H E) B := by
  let e := snd H E
  exact bool_and' (binary_lt' e.fst' e.snd') (bool_not.comp ColourApexFold.adjacent_poly)

theorem selected_poly : ComputableInPolyTime selected H Es := by
  have candidates : ComputableInPolyTime pool H Es :=
    StarHorn.pairs_poly.comp ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V Es))
  have shortlist : ComputableInPolyTime (fun g : ColourGraph => (pool g).filter (eligible g)) H Es :=
    filterWithInput (test := fun (g : ColourGraph) (e : Edge) => eligible g e) candidates eligible_poly
  unfold selected
  exact filterWithInput (test := fun (g : ColourGraph) (e : Edge) => refutesEdge g e) shortlist refutes_edge_poly

private theorem equations_poly : ComputableInPolyTime equations H Ks :=
  (map ((const (encOut := B) false).prod (id' (encIn := E)))).comp selected_poly

theorem facts_poly : ComputableInPolyTime facts H C :=
  listAppend' board_poly (units_poly.comp equations_poly)

theorem reduce_poly : ComputableInPolyTime reduce H OH := by
  let g := fst H C
  let b := snd H C
  let accepts := HornSAT.computableInPolyTime_solve.comp b
  let least := HornSAT.computableInPolyTime_forced.comp b
  let result := (optionSome H).comp (transfer_poly.comp (g.prod least))
  exact (accepts.ite result (const (encOut := OH) none)).comp ((id' (encIn := H)).prod facts_poly)

theorem solve_reduced_poly (cap : Nat) : ComputableInPolyTime (solveReduced cap) H O :=
  optionElimWithInput (body := fun (_ : ColourGraph) h => Joint.solveGraph cap h)
    reduce_poly (const (encOut := O) (some false))
    ((Joint.solve_graph_poly cap).comp (snd H H))

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  (optionElimWithInput (body := fun (_ : ColourGraph) answer => some answer)
    (solve_reduced_poly cap) (Joint.solve_graph_poly cap) ((optionSome B).comp (snd H B))).of_enc_eq
    (fun g => by
      unfold solveGraph
      cases solveReduced cap g <;> rfl)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq (fun f => by
      unfold solveCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure
