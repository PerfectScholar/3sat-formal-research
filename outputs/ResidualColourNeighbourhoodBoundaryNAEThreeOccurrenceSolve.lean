import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrenceNative
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceSolve
import ResidualColourNeighbourhoodBoundaryNAEThreeArmLower
import ResidualNAEClosureFixtures

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.GuardedPairSolver

open CanonicalResidual.NAE.LowOccurrence
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable)

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev H := encPair (encList encNat) (encList (encPair encNat encNat))

def solveResidual (f : Formula) : Option Bool :=
  LowDegreeSolver.finish (GuardedPairs.close f)

theorem solve_residual_exact {f : Formula} {b : Bool} (out : solveResidual f = some b) :
    b = true ↔ f.NAESatisfiable :=
  (LowDegreeSolver.finish_exact out).trans (GuardedPairs.close_projects f).sat

theorem solve_residual_poly : ComputableInPolyTime solveResidual C O :=
  LowDegreeSolver.finish_poly.comp GuardedPairs.close_poly

def solveSource (f : Formula) : Option Bool :=
  (solveResidual f).orElse (fun _ => LowDegreeSolver.solveSource f)

theorem solve_source_exact {f : Formula} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases h : solveResidual f with
  | none => exact LowDegreeSolver.solve_source_exact width (by simpa [solveSource,h] using out)
  | some a => exact solve_residual_exact (h.trans (by simpa [solveSource,h] using out))

theorem solve_source_poly : ComputableInPolyTime solveSource C O :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    solve_residual_poly LowDegreeSolver.solve_source_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : solveResidual f <;> simp [solveSource,h])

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

def Remaining (f : Formula) : Prop :=
  DistinctNames f ∧ smallRow f ≠ true ∧ f ≠ [] ∧ GuardedPairs.step f = f

private def finishCore (fallback : Formula → Bool) (f : Formula) : Bool :=
  if smallRow f then false else if f.isEmpty then true else fallback f

def complete (fallback : Formula → Bool) (f : Formula) : Bool :=
  finishCore fallback (GuardedPairs.close f)

theorem complete_exact (fallback : Formula → Bool)
    (sound : ∀ f, Remaining f → (fallback f = true ↔ f.NAESatisfiable)) (f : Formula) :
    complete fallback f = true ↔ f.NAESatisfiable := by
  let g := GuardedPairs.close f
  have proj : g.NAESatisfiable ↔ f.NAESatisfiable := (GuardedPairs.close_projects f).sat
  change finishCore fallback g = true ↔ _
  rw [← proj]
  by_cases small : smallRow g = true
  · rw [finishCore,ite_eq_left small]
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (small_unsat small h).elim⟩
  by_cases empty : g = []
  · rw [finishCore,ite_eq_right small,empty]
    exact iff_of_true rfl ⟨fun _ => false,rfl⟩
  have proper : DistinctNames g := (GuardedPairs.rounds_valid (normalize_distinct f) _).shape
  have live : g.isEmpty ≠ true := fun h => empty (List.isEmpty_iff.mp h)
  rw [finishCore,ite_eq_right small,ite_eq_right live]
  exact sound g ⟨proper,small,empty,GuardedPairs.close_fixed f⟩

theorem complete_poly {fallback : Formula → Bool} (time : ComputableInPolyTime fallback C B) :
    ComputableInPolyTime (complete fallback) C B :=
  (small_row_poly.ite (const false)
    ((listIsEmpty' (encClause encNat)).ite (const true) time)).comp GuardedPairs.close_poly

theorem P_eq_NP_if_decides_fixed_cores (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (sound : ∀ f, Remaining f → (fallback f = true ↔ f.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => EUThreeSAT.syntaxCheck f && complete fallback f,
      bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (complete_poly time),fun f => ?_⟩
    change (f.IsExactThreeDistinct ∧ f.NAESatisfiable) ↔ _
    simp only [Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff,complete_exact fallback sound]
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

private def overlap (sgn : Bool) : Formula :=
  [[(6,true),(0,sgn),(1,true)],[(6,true),(0,true),(2,true)],[(6,true),(0,true),(3,true)],
   [(1,true),(2,true),(3,true)],[(1,true),(2,true),(3,false)]]

theorem matched_guard :
    (overlap true).map (List.map Prod.fst) = (overlap false).map (List.map Prod.fst) ∧
    (GuardedPairs.offer (overlap true) 6).isSome = true ∧
    GuardedPairs.offer (overlap false) 6 = none := by
  decide +kernel

theorem closed_overlap_is_peeled :
    core (overlap true) = overlap true ∧ GuardedPairs.close (overlap true) = [] := by
  decide +kernel

theorem raw_overlap_replayed : solveCNF (rawColourQuery (graph (bank (overlap true)))) = some true := by
  have width : (overlap true).IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  rw [raw_image_replay width]
  simp [solveSource,solveResidual,closed_overlap_is_peeled.2,LowDegreeSolver.finish,smallRow]

private def fanoControl : Formula :=
  CanonicalResidual.NAE.fanoTriples.map (List.map (fun v => (v,true)))

theorem fano_guarded_fixed :
    GuardedPairs.close fanoControl = fanoControl ∧ smallRow fanoControl = false := by
  decide +kernel

#print axioms solve_residual_exact
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms raw_image_replay
#print axioms P_eq_NP_if_decides_fixed_cores
#print axioms matched_guard
#print axioms closed_overlap_is_peeled
#print axioms raw_overlap_replayed
#print axioms fano_guarded_fixed

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.GuardedPairSolver

