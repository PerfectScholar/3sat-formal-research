import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAuxNative
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin

set_option maxRecDepth 20000

def finish (s : Board) : Option Bool := (Mixed.boundedVerdict 5 s).orElse (fun _ => Affine.verdict s)

theorem finish_exact {s : Board} {b : Bool} (hit : finish s = some b) :
    b = true ↔ BoardSat s := by
  cases h : Mixed.boundedVerdict 5 s with
  | none => exact Affine.verdict_exact (by simpa [finish,h] using hit)
  | some a => exact Mixed.boundedVerdict_exact (h.trans (by simpa [finish,h] using hit))

def solveBoard (s : Board) : Option Bool :=
  (finish (close s)).orElse (fun _ => Mixed.solveBoard s)

theorem solveBoard_exact {s : Board} {b : Bool} (hit : solveBoard s = some b) :
    b = true ↔ BoardSat s := by
  cases h : finish (close s) with
  | none => exact Mixed.solveBoard_exact (by simpa [solveBoard,h] using hit)
  | some a => exact (finish_exact (h.trans (by simpa [solveBoard,h] using hit))).trans (close_sat s)

theorem solves_prior {s : Board} {b : Bool} (old : Mixed.solveBoard s = some b) :
    solveBoard s = some b := by
  cases h : finish (close s) with
  | none => simp [solveBoard,h,old]
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((finish_exact h).trans (close_sat s)).trans (Mixed.solveBoard_exact old).symm
    cases a <;> cases b <;> simp_all [solveBoard]

def solve (f : Formula) : Option Bool := (solveBoard ([],f)).orElse (fun _ => Mixed.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases h : solveBoard ([],f) with
  | none => exact Mixed.solve_exact (by simpa [solve,h] using found)
  | some a =>
    have board := solveBoard_exact (h.trans (by simpa [solve,h] using found))
    simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using board

private abbrev M := encPair XORSAT.encoding encCNF
private abbrev O := encOption encBool

theorem solveBoard_poly : ComputableInPolyTime solveBoard M O := by
  have finishCode : ComputableInPolyTime finish M O :=
    Mixed.verdictOrElse_poly (Mixed.boundedVerdict_poly 5) Affine.verdict_poly
  exact Mixed.verdictOrElse_poly (finishCode.comp close_poly) Mixed.solveBoard_poly

theorem solve_poly : ComputableInPolyTime solve encCNF O :=
  Mixed.verdictOrElse_poly (solveBoard_poly.comp ((const []).prod id')) Mixed.solve_poly

#print axioms finish_exact
#print axioms solveBoard_exact
#print axioms solves_prior
#print axioms solve_exact
#print axioms solveBoard_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux
