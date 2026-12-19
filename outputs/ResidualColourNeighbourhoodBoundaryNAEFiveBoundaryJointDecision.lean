import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryJointNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open FourBoundary.Affine (Board BoardSat)

set_option maxRecDepth 21000

def finish (s : Board) : Option Bool :=
  (FourBoundary.Affine.Joint.Mixed.boundedVerdict 7 s).orElse (fun _ => FourBoundary.Affine.verdict s)

theorem finish_exact {s : Board} {b : Bool} (found : finish s = some b) :
    b = true ↔ BoardSat s := by
  cases h : FourBoundary.Affine.Joint.Mixed.boundedVerdict 7 s with
  | none => exact FourBoundary.Affine.verdict_exact (by simpa [finish,h] using found)
  | some a =>
    exact FourBoundary.Affine.Joint.Mixed.boundedVerdict_exact (h.trans (by simpa [finish,h] using found))

def solveBoard (s : Board) : Option Bool :=
  (finish (close s)).orElse (fun _ => FourBoundary.Affine.Joint.Mixed.Aux.solveBoard s)

theorem solveBoard_exact {s : Board} {b : Bool} (found : solveBoard s = some b) :
    b = true ↔ BoardSat s := by
  cases h : finish (close s) with
  | none => exact FourBoundary.Affine.Joint.Mixed.Aux.solveBoard_exact (by simpa [solveBoard,h] using found)
  | some a => exact (finish_exact (h.trans (by simpa [solveBoard,h] using found))).trans (close_sat s)

theorem solves_prior {s : Board} {b : Bool} (old : FourBoundary.Affine.Joint.Mixed.Aux.solveBoard s = some b) :
    solveBoard s = some b := by
  cases h : finish (close s) with
  | none => simp [solveBoard,h,old]
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((finish_exact h).trans (close_sat s)).trans
        (FourBoundary.Affine.Joint.Mixed.Aux.solveBoard_exact old).symm
    cases a <;> cases b <;> simp_all [solveBoard]

def solve (f : Formula) : Option Bool :=
  (solveBoard ([],f)).orElse (fun _ => FourBoundary.Affine.Joint.Mixed.Aux.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases h : solveBoard ([],f) with
  | none => exact FourBoundary.Affine.Joint.Mixed.Aux.solve_exact (by simpa [solve,h] using found)
  | some a =>
    have board := solveBoard_exact (h.trans (by simpa [solve,h] using found))
    simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using board

private abbrev M := encPair XORSAT.encoding encCNF
private abbrev O := encOption encBool

theorem solveBoard_poly : ComputableInPolyTime solveBoard M O := by
  have finishCode : ComputableInPolyTime finish M O :=
    FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (FourBoundary.Affine.Joint.Mixed.boundedVerdict_poly 7)
      FourBoundary.Affine.verdict_poly
  exact FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (finishCode.comp close_poly)
    FourBoundary.Affine.Joint.Mixed.Aux.solveBoard_poly

theorem solve_poly : ComputableInPolyTime solve encCNF O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (solveBoard_poly.comp ((const []).prod id'))
    FourBoundary.Affine.Joint.Mixed.Aux.solve_poly

def widthCheck (f : Formula) : Bool := f.all (fun row => decide (row.length ≤ 3))

theorem widthCheck_exact (f : Formula) : widthCheck f = true ↔ ∀ row ∈ f, row.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

theorem widthCheck_poly : ComputableInPolyTime widthCheck encCNF encBool := by
  let row := encClause encNat
  have short : ComputableInPolyTime (fun d : Formula × Clause Nat => decide (d.2.length ≤ 3))
      (encPair encCNF row) encBool :=
    (unary_le' (length_list (encPair encNat encBool)) (const 3)).comp (snd encCNF row)
  exact allWithInput (test := fun (_ : Formula) (c : Clause Nat) => decide (c.length ≤ 3))
    (id' (encIn := encCNF)) short

def decision (f : Formula) : Bool := widthCheck f && (solve f).getD false

theorem decision_poly : ComputableInPolyTime decision encCNF encBool :=
  bool_and' widthCheck_poly (optionGetDWithInput solve_poly (const false))

theorem P_eq_NP_of_total_ternary
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision,decision_poly,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have check := (widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,check,found] using (solve_exact found).symm
  · have check : widthCheck f = false := Bool.eq_false_of_not_eq_true (fun yes => valid ((widthCheck_exact f).mp yes))
    simp [decision,valid,check]

#print axioms solveBoard_exact
#print axioms solves_prior
#print axioms solve_exact
#print axioms solveBoard_poly
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
