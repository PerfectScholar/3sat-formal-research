import ResidualColourNeighbourhoodBoundaryNAEEdgeDecodeNative
import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrenceSolve
import ResidualColourNeighbourhoodBoundaryNAERetainedPaths

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeQuotientSolver

open CanonicalResidual.NAE.LowOccurrence
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary (plan plan_poly)
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Colourable)

set_option maxRecDepth 18500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev H := encPair (encList N) (encList (encPair N N))

def twins (f : Formula) (x : Nat) : List Nat :=
  f.distinctVars.filter (fun y => y != x && hitRows f y == hitRows f x)

def inferredMask (f : Formula) : List Nat :=
  f.distinctVars.filter (fun x => (twins f x).length == 1)

private theorem twins_poly : ComputableInPolyTime (fun p : Formula × Nat => twins p.1 p.2)
    (encPair C N) V := by
  let ctx := fst (encPair C N) N
  let x := ctx.snd'
  let y := snd (encPair C N) N
  let first := hit_poly.comp ctx
  let next := hit_poly.comp (ctx.fst'.prod y)
  let separate := bool_not.comp (beq y x)
  let same := beq next first
  exact filterWithInput (test := fun (p : Formula × Nat) y => y != p.2 && hitRows p.1 y == hitRows p.1 p.2)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) (bool_and' separate same)

theorem inferred_mask_poly : ComputableInPolyTime inferredMask C V :=
  filterWithInput (test := fun (f : Formula) x => (twins f x).length == 1)
    (CNF.computableInPolyTime_distinctVars N) (beq ((length_list_binary N).comp twins_poly) (const 1))

def solveDecoded (g : Formula) : Option Bool :=
  (GuardedPairSolver.solveResidual g).orElse (fun _ =>
    if EUThreeSAT.syntaxCheck g then PhaseGroups.solveSource g else none)

theorem solve_decoded_exact {g : Formula} {b : Bool} (out : solveDecoded g = some b) :
    b = true ↔ g.NAESatisfiable := by
  cases first : GuardedPairSolver.solveResidual g with
  | none =>
    have next : (if EUThreeSAT.syntaxCheck g then PhaseGroups.solveSource g else none) = some b := by
      simpa [solveDecoded,first] using out
    split at next
    next arity => exact PhaseGroups.solve_source_exact ((EUThreeSAT.syntaxCheck_iff g).mp arity) next
    next _ => contradiction
  | some a => exact GuardedPairSolver.solve_residual_exact (first.trans (by simpa [solveDecoded,first] using out))

private theorem or_else_poly {α : Type} {enc : α ↪ List Bool} {first rest : α → Option Bool}
    (f : ComputableInPolyTime first enc O) (g : ComputableInPolyTime rest enc O) :
    ComputableInPolyTime (fun a => (first a).orElse (fun _ => rest a)) enc O :=
  (optionElimWithInput (body := fun (_ : α) b => some b)
    f g ((optionSome B).comp (snd enc B))).of_enc_eq (fun a => by cases first a <;> rfl)

theorem solve_decoded_poly : ComputableInPolyTime solveDecoded C O :=
  or_else_poly GuardedPairSolver.solve_residual_poly
    (EUThreeSAT.computableInPolyTime_syntaxCheck.ite PhaseGroups.solve_source_poly (const none))

def solveMasked (f : Formula) (h : List Nat) : Option Bool :=
  (decode f h).bind solveDecoded

theorem solve_masked_exact {f : Formula} {h : List Nat} {b : Bool} (out : solveMasked f h = some b) :
    b = true ↔ f.NAESatisfiable := by
  obtain ⟨g,read,decided⟩ := Option.bind_eq_some_iff.mp out
  exact (solve_decoded_exact decided).trans (decode_sat read).symm

theorem solve_masked_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => solveMasked p.1 p.2) (encPair C V) O :=
  (optionElimWithInput (body := fun (_ : Formula × List Nat) g => solveDecoded g)
    decode_poly (const none) (solve_decoded_poly.comp (snd (encPair C V) C))).of_enc_eq (fun p => by
      cases h : decode p.1 p.2 <;> simp [solveMasked,h])

def solveSource (f : Formula) : Option Bool :=
  (solveMasked f (inferredMask f)).orElse (fun _ =>
    (solveMasked f (plan f)).orElse (fun _ => GuardedPairSolver.solveSource f))

theorem solve_source_exact {f : Formula} (width : f.IsExactThreeDistinct) {b : Bool}
    (out : solveSource f = some b) : b = true ↔ f.NAESatisfiable := by
  cases first : solveMasked f (inferredMask f) with
  | some a => exact solve_masked_exact (first.trans (by simpa [solveSource,first] using out))
  | none =>
    cases next : solveMasked f (plan f) with
    | some a => exact solve_masked_exact (next.trans (by simpa [solveSource,first,next] using out))
    | none => exact GuardedPairSolver.solve_source_exact width (by simpa [solveSource,first,next] using out)

attribute [local irreducible] solveMasked inferredMask GuardedPairSolver.solveSource in
theorem solve_source_poly : ComputableInPolyTime solveSource C O := by
  have first : ComputableInPolyTime (fun f : Formula => solveMasked f (inferredMask f)) C O :=
    solve_masked_poly.comp ((id' (encIn := C)).prod inferred_mask_poly)
  have next : ComputableInPolyTime (fun f : Formula => solveMasked f (plan f)) C O :=
    solve_masked_poly.comp ((id' (encIn := C)).prod plan_poly)
  unfold solveSource
  exact or_else_poly first (or_else_poly next GuardedPairSolver.solve_source_poly)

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

theorem solve_cnf_exact {f : Formula} {b : Bool} (out : solveCNF f = some b) :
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

theorem decoded_decides_of_common {g : Formula} (width : g.IsExactThreeDistinct)
    {v : Nat} (common : shares g v = true) : (solveDecoded g).isSome = true := by
  obtain ⟨b,hit⟩ := solve_source_decides_of_common common
  have syntaxOK := (EUThreeSAT.syntaxCheck_iff _).mpr width
  cases first : GuardedPairSolver.solveResidual g <;>
    simp [solveDecoded,first,syntaxOK,PhaseGroups.solveSource,hit]

#print axioms inferred_mask_poly
#print axioms solve_masked_exact
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms raw_image_replay

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeQuotientSolver

