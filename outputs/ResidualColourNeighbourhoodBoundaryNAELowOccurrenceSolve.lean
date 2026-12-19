import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceNative
import ResidualNAEClosureFixtures

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.LowDegreeSolver

open CanonicalResidual.NAE.LowOccurrence
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev H := encPair (encList N) (encList (encPair N N))

def finish (f : Formula) : Option Bool :=
  if smallRow f then some false
  else if f.isEmpty then some true
  else FactoredPhase.evalPhase (paired f)

theorem finish_exact {f : Formula} {b : Bool} (out : finish f = some b) :
    b = true ↔ f.NAESatisfiable := by
  by_cases short : smallRow f = true
  · have decided : b = false := by simpa [finish,short,eq_comm] using out
    subst b
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (small_unsat short h).elim⟩
  by_cases empty : f = []
  · subst f
    have decided : b = true := by simpa [finish,smallRow,eq_comm] using out
    exact iff_of_true decided ⟨fun _ => false,rfl⟩
  have result : FactoredPhase.evalPhase (paired f) = some b := by simpa [finish,short,empty] using out
  exact (FactoredPhase.eval_sound result).trans (exists_congr fun a => by rw [paired_eval])

theorem finish_poly : ComputableInPolyTime finish C O := by
  let flipLit : ComputableInPolyTime flip (encPair N B) (encPair N B) :=
    (fst N B).prod (bool_not.comp (snd N B))
  let pair : ComputableInPolyTime paired C C := listAppend' id' (map (map flipLit))
  exact small_row_poly.ite (const (some false))
    ((listIsEmpty' R).ite (const (some true)) (FactoredPhase.evalPhase_poly.comp pair))

def solveLow (f : Formula) : Option Bool := finish (core f)

theorem solve_low_exact {f : Formula} {b : Bool} (out : solveLow f = some b) :
    b = true ↔ f.NAESatisfiable :=
  (finish_exact out).trans (core_projects f).sat

theorem solve_low_poly : ComputableInPolyTime solveLow C O :=
  finish_poly.comp core_poly

theorem degree_two_decided {f : Formula} (degree : ∀ x, f.vars.count x ≤ 2) :
    (solveLow f).isSome = true := by
  rcases degree_two_reaches_terminal degree with short | empty
  · simp [solveLow,finish,short]
  · simp [solveLow,finish,empty,smallRow]

def solveSource (f : Formula) : Option Bool :=
  (solveLow f).orElse (fun _ => PhaseGroups.solveSource f)

theorem solve_source_exact {f : Formula} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases low : solveLow f with
  | none => exact PhaseGroups.solve_source_exact width (by simpa [solveSource,low] using out)
  | some a =>
    exact solve_low_exact (low.trans (by simpa [solveSource,low] using out))

theorem solve_source_poly : ComputableInPolyTime solveSource C O :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    solve_low_poly PhaseGroups.solve_source_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : solveLow f <;> simp [solveSource,h])

theorem degree_two_source_decided {f : Formula} (degree : ∀ x, f.vars.count x ≤ 2) :
    (solveSource f).isSome = true := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (degree_two_decided degree)
  simp [solveSource,h]

def solveGraph (g : Graph) : Option Bool := (recover g).bind solveSource

theorem solve_graph_exact {g : Graph} {b : Bool} (out : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨f,found,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_source_exact (recover_exact.mp found).1 result).trans (recovered_colour_iff found).symm

private theorem solve_graph_poly : ComputableInPolyTime solveGraph H O :=
  (optionElimWithInput (body := fun (_ : Graph) f => solveSource f) recover_poly
    (const (encOut := O) none) (solve_source_poly.comp (snd H C))).of_enc_eq (fun g => by
      cases h : recover g <;> simp [solveGraph,h])

def solveCNF (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind solveGraph

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (out : solveCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_graph_exact result).trans ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem solve_cnf_poly : ComputableInPolyTime solveCNF C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph g) (read_colour_graph_poly.comp parity_source_poly)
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

theorem raw_degree_two_decided {f : Formula} (width : f.IsExactThreeDistinct)
    (degree : ∀ x, f.vars.count x ≤ 2) :
    (solveCNF (rawColourQuery (graph (bank f)))).isSome = true := by
  rw [raw_image_replay width]
  exact degree_two_source_decided degree

private def cancelled : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(2,true),(3,true)]]

private def retained : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(2,false),(3,true)]]

theorem matched_fusions :
    cancelled.map (List.map Prod.fst) = retained.map (List.map Prod.fst) ∧
    replacement cancelled 0 = some [] ∧
    replacement retained 0 = some [[(1,true),(2,true),(3,false)]] := by
  decide +kernel

theorem wider_fusion :
    replacement [[(0,true),(1,true),(2,true)],[(0,true),(3,true),(4,true)]] 0 =
      some [[(1,true),(2,true),(3,false),(4,false)]] := by
  decide +kernel

private def conflictingBinary : Formula := [[(0,true),(1,true)],[(0,true),(1,false)]]

theorem conflict_replayed : solveLow conflictingBinary = some false := by
  have short : smallRow (core conflictingBinary) = true := by decide +kernel
  simp [solveLow,finish,short]

/-- Each name is an edge of the complete bipartite graph between the row
and column triples. Every name is used twice. -/
private def bipartiteControl : Formula :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],[(6,true),(7,true),(8,true)],
   [(0,true),(3,true),(6,true)],[(1,true),(4,true),(7,true)],[(2,true),(5,true),(8,true)]]

theorem bipartite_raw_decision :
    Recovery.solveCNF (rawColourQuery (graph (bank bipartiteControl))) = none ∧
      solveCNF (rawColourQuery (graph (bank bipartiteControl))) = some true := by
  have width : bipartiteControl.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  have prior : Recovery.solveSource bipartiteControl = none := by decide +kernel
  have empty : core bipartiteControl = [] := by decide +kernel
  exact ⟨(Recovery.raw_image_replay width).trans prior,
    (raw_image_replay width).trans (by simp [solveSource,solveLow,empty,finish,smallRow])⟩

private def fanoControl : Formula :=
  CanonicalResidual.NAE.fanoTriples.map (List.map (fun v => (v,true)))

theorem fano_peeling_stalls :
    core fanoControl = fanoControl ∧ smallRow (core fanoControl) = false := by
  decide +kernel

#print axioms finish_exact
#print axioms solve_low_exact
#print axioms solve_low_poly
#print axioms degree_two_decided
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms raw_image_replay
#print axioms raw_degree_two_decided
#print axioms matched_fusions
#print axioms wider_fusion
#print axioms conflict_replayed
#print axioms bipartite_raw_decision
#print axioms fano_peeling_stalls

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.LowDegreeSolver

