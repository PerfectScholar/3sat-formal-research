import ResidualColourNeighbourhoodBoundaryNAEEdgeLocalNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeLocalSolver

open CanonicalResidual.NAE.LowOccurrence
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev H := encPair (encList N) (encList (encPair N N))

def solveReduced (f : Formula) : Option Bool :=
  EdgeQuotientSolver.solveDecoded (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run f).1

theorem solve_reduced_exact {f : Formula} {b : Bool} (out : solveReduced f = some b) :
    b = true ↔ f.NAESatisfiable :=
  (EdgeQuotientSolver.solve_decoded_exact out).trans (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.rounds_spec f f.distinctVars.length).sat.symm

private theorem solve_reduced_poly : ComputableInPolyTime solveReduced C O :=
  EdgeQuotientSolver.solve_decoded_poly.comp ((fst C V).comp CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run_poly)

def solveSource (f : Formula) : Option Bool :=
  (solveReduced f).orElse (fun _ => EdgeQuotientSolver.solveSource f)

theorem solve_source_exact {f : Formula} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases first : solveReduced f with
  | some a => exact solve_reduced_exact (first.trans (by simpa [solveSource,first] using out))
  | none => exact EdgeQuotientSolver.solve_source_exact width (by simpa [solveSource,first] using out)

attribute [local irreducible] solveReduced EdgeQuotientSolver.solveSource in
theorem solve_source_poly : ComputableInPolyTime solveSource C O :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    solve_reduced_poly EdgeQuotientSolver.solve_source_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : solveReduced f <;> simp [solveSource,h])

def solveGraph (g : Graph) : Option Bool := (recover g).bind solveSource

theorem solve_graph_exact {g : Graph} {b : Bool} (out : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨f,found,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_source_exact (recover_exact.mp found).1 result).trans (recovered_colour_iff found).symm

private theorem solve_graph_poly : ComputableInPolyTime solveGraph H O :=
  (optionElimWithInput (body := fun (_ : Graph) f => solveSource f) recover_poly
    (const (encOut := O) none) (solve_source_poly.comp (snd H C))).of_enc_eq (fun g => by
      cases h : recover g <;> simp [solveGraph,h])

def solveCNF (f : Formula) : Option Bool :=
  (readColourGraph (paritySource f)).bind solveGraph

theorem solve_cnf_exact {f : Formula} {b : Bool} (out : solveCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_graph_exact result).trans ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem solve_cnf_poly : ComputableInPolyTime solveCNF C O :=
  (optionElimWithInput (body := fun (_ : Formula) g => solveGraph g) (read_colour_graph_poly.comp parity_source_poly)
    (const (encOut := O) none) (solve_graph_poly.comp (snd C H))).of_enc_eq (fun f => by
      cases h : readColourGraph (paritySource f) <;> simp [solveCNF,h])

theorem raw_image_replay {f : Formula} (width : f.IsExactThreeDistinct) :
    solveCNF (rawColourQuery (graph (bank f))) = solveSource f := by
  let g := graph (bank f)
  have scope : ColourApexFold.SquareParityPadding.Scoped g := by
    intro e used
    have cover := actual_site_cover f
    obtain ⟨s,part,inside⟩ := cover.covers e used
    obtain ⟨left,right⟩ := (cover.legal s part).1 e inside
    exact ⟨cover.names s part left,cover.names s part right⟩
  have read : readColourGraph (paritySource (rawColourQuery g)) = some (g.1.dedup,g.2) := by
    rw [raw_colour_source_exact (canonical_incident f)]
    exact read_colour_recovers scope (canonical_loopless f)
  have same : SameGraph (g.1.dedup,g.2) g := ⟨fun _ => List.mem_dedup,fun _ _ => rfl⟩
  have rebuilt := recover_exact.mpr ⟨width,same⟩
  simp [solveCNF,read,g,solveGraph,rebuilt]

abbrev residual (f : Formula) : Formula :=
  (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run f).1

theorem P_eq_NP_if_decides_local_fixed (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (exact : ∀ g, CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.locate g = none →
      (∃ f, f.IsExactThreeDistinct ∧ residual f = g) → (fallback g = true ↔ g.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have reduce : ComputableInPolyTime residual C C :=
    (fst C V).comp CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run_poly
  have solves : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => EUThreeSAT.syntaxCheck f && fallback (residual f),
      bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (time.comp reduce),fun f => ?_⟩
    change (f.IsExactThreeDistinct ∧ f.NAESatisfiable) ↔ _
    rw [Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff]
    have preserved : f.NAESatisfiable ↔ (residual f).NAESatisfiable :=
      (rounds_spec f f.distinctVars.length).sat
    have halted : CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.locate
        (residual f) = none := run_depleted f
    exact and_congr_right (fun shape => preserved.trans (exact (residual f) halted ⟨f,shape,rfl⟩).symm)
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P solves enc

#print axioms solve_reduced_exact
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms raw_image_replay
#print axioms P_eq_NP_if_decides_local_fixed

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeLocalSolver

