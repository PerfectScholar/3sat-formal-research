import ResidualColourNeighbourhoodBoundaryNAEPhaseGroups

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups

open Cslib.Logic.PL
open ColourApexFold (Graph Colourable)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

theorem compiled_sat {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    (compile f).Satisfiable ↔ f.NAESatisfiable := by
  change (∃ a, (compile f).eval a = true) ↔ ∃ a, f.evalNAE a = true
  exact exists_congr (compile_exact width)

theorem compiled_anchor_sat {f : CNF Nat} (width : f.IsExactThreeDistinct) (p : Nat) :
    ((compile f).restrict p true).Satisfiable ↔ f.NAESatisfiable := by
  calc
    _ ↔ (binaryRemainder f p).Satisfiable := by
      apply exists_congr
      intro a
      rw [binaryRemainder,CNF.eval_restrict,CNF.eval_restrict,paired_eval,compile_exact width]
    _ ↔ _ := binary_remainder_exact f p

def afterAnchor (f : CNF Nat) (p : Nat) : Option Bool :=
  FactoredPhase.evalPhase (f.restrict p true)

def tryAnchors (f : CNF Nat) : Option Bool :=
  f.distinctVars.findSome? (afterAnchor f)

def onCompiled (f : CNF Nat) : Option Bool :=
  (FactoredPhase.evalPhase f).orElse (fun _ => tryAnchors f)

theorem on_compiled_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : onCompiled (compile f) = some b) : b = true ↔ f.NAESatisfiable := by
  cases base : FactoredPhase.evalPhase (compile f) with
  | some answer =>
    have done : FactoredPhase.evalPhase (compile f) = some b :=
      base.trans (by simpa only [onCompiled,base,Option.orElse_some] using out)
    exact (FactoredPhase.eval_sound done).trans (compiled_sat width)
  | none =>
    have next : tryAnchors (compile f) = some b := by simpa only [onCompiled,base,Option.orElse_none] using out
    obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some next
    exact (FactoredPhase.eval_sound found).trans (compiled_anchor_sat width p)

def solveSource (f : CNF Nat) : Option Bool :=
  (Recovery.solveSource f).orElse (fun _ => onCompiled (compile f))

theorem solve_source_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases prior : Recovery.solveSource f with
  | some a =>
    exact Recovery.solve_source_exact width
      (prior.trans (by simpa only [solveSource,prior,Option.orElse_some] using out))
  | none => exact on_compiled_exact width (by simpa only [solveSource,prior,Option.orElse_none] using out)

theorem binary_groups_decided {f : CNF Nat}
    (multiple : ∀ w ∈ scopes (tags f), (codes (tags f) w).length ≠ 1) :
    (solveSource f).isSome = true := by
  have thin := compile_binary multiple
  have decisive := FactoredPhase.complete_if_local_hits
    (f := compile f) (fun r used => (thin r used).trans (by decide)) (by
      intro q used
      refine ⟨0,fun c hc long => ?_⟩
      exact (Nat.not_le_of_lt long (thin c (FactoredPhase.scope_rows used hc))).elim)
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp decisive
  cases prior : Recovery.solveSource f <;> simp [solveSource,prior,onCompiled,found]

def solveGraph (g : Graph) : Option Bool := (recover g).bind solveSource

theorem solve_graph_exact {g : Graph} {b : Bool} (out : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨f,found,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_source_exact (recover_exact.mp found).1 result).trans (recovered_colour_iff found).symm

def solveCNF (q : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource q)).bind solveGraph

theorem solve_cnf_exact {q : CNF Nat} {b : Bool} (out : solveCNF q = some b) :
    b = true ↔ q.Satisfiable := by
  obtain ⟨g,read,result⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_graph_exact result).trans ((read_colour_exact read).symm.trans (parity_source_sat q))

theorem raw_image_replay {f : CNF Nat} (width : f.IsExactThreeDistinct) :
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

#print axioms compiled_anchor_sat
#print axioms binary_groups_decided
#print axioms solve_cnf_exact
#print axioms raw_image_replay

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups
