import ResidualCyclicWindowProjectedAffineEntry
import ResidualScopeConsistencyExamples

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ProjectionWidth.RelativeBorder (Border Phase)
open PairProjection.ThreeBoundary (block)
open SameScopeTrim (value words)
open ScopeConsistency (Tables Models Reads tetrahedron)
open ScopeAffineSamples (xorTriple)

set_option maxHeartbeats 5500000

private def gadget (e : Border) (v : Nat) (bad : List Phase) : Formula :=
  [[(e.1,false),(v,true)],[(e.1,true),(v,false)]] ++ bad.map (block (v,e.2.1,e.2.2))

private def group (e : Border) (v : Nat) (bad : List Phase) : Formula :=
  [v,v+1,v+2,v+3].flatMap fun x => gadget e x bad

private def parityBad (odd : Bool) : List Phase :=
  ProjectionWidth.RelativeBorder.phases.filter fun s => ((s.1 != s.2.1) != s.2.2) != odd

def projectedTetrahedron (odd : Bool) : Formula :=
  group (0,1,2) 6 (parityBad odd) ++ group (0,3,4) 10 (parityBad false) ++
    group (1,3,5) 14 (parityBad false) ++ group (2,4,5) 18 (parityBad false)

theorem projected_cycle_shape :
    (ProjectedScopeBoard.selected (projectedTetrahedron false)).length = 16 ∧
      (ProjectedScopeBoard.board (projectedTetrahedron false)).length = 4 ∧
      ScopeConsistency.checkOrder ((ProjectedScopeBoard.board (projectedTetrahedron false)).map Prod.fst) = false := by
  decide +kernel

private def fromIndices (ns : List Nat) (allowed : List Nat) : SameScopeTrim.Table :=
  (ns,(words.zipIdx.filter fun w => allowed.contains w.2).map Prod.fst)

def pairControl : Tables :=
  [fromIndices [4,3,2] [0,2,3,4,5,6,7],
    fromIndices [3,2,1] [1,2,4,7],
    fromIndices [2,1,0] [1,2,5,6],
    fromIndices [1,0,4] [0,3,5,6,7]]

def rejectedAffine : Tables :=
  [fromIndices [0,1,2] [0,3,5,6],fromIndices [0,3,4] [0,1,6,7],
    fromIndices [3,1,2] [1,2,3,4,5,6,7]]

private def a₁ (v : Nat) : Bool := ([1,2] : List Nat).contains v
private def a₂ (v : Nat) : Bool := ([0,2,3] : List Nat).contains v
private def a₃ (v : Nat) : Bool := ([0,1,3] : List Nat).contains v

private def reads (a : Nat → Bool) (t : SameScopeTrim.Table) : Bool :=
  t.2.any fun w => t.1.all fun v => value t.1 w v == a v

private theorem reads_exact (a : Nat → Bool) (t : SameScopeTrim.Table) : reads a t = true ↔ Reads t a := by
  simp only [reads,Reads,List.any_eq_true,List.all_eq_true,beq_iff_eq]

private theorem models_checked {ts : Tables} {a : Nat → Bool} (r : ts.all (reads a) = true) :
    Models ts a :=
  fun t used => (reads_exact a t).mp (List.all_eq_true.mp r t used)

theorem nonaffine_control : solveTables rejectedAffine = none := by
  have h₁ : Models rejectedAffine a₁ := models_checked (by decide +kernel)
  have h₂ : Models rejectedAffine a₂ := models_checked (by decide +kernel)
  have h₃ : Models rejectedAffine a₃ := models_checked (by decide +kernel)
  have proper : Small rejectedAffine := by
    intro t used
    simp only [rejectedAffine,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> decide
  apply non_affine_declines proper h₁ h₂ h₃
  intro model
  let last := fromIndices [3,1,2] [1,2,3,4,5,6,7]
  have read := (reads_exact (xorTriple a₁ a₂ a₃) last).mpr (model last (by simp [last,rejectedAffine]))
  have fails : reads (xorTriple a₁ a₂ a₃) last = false := by decide +kernel
  simp [fails] at read


def feedbackControl : Tables :=
  [fromIndices [0,1,2] [1,2,4,7],
    fromIndices [0,3,4] [0,2,3,5,6,7],
    fromIndices [1,3,5] [3,5,6],
    fromIndices [2,4,5] [0,3,5,6]]

theorem feedback_arc_fixed : ScopeConsistency.step feedbackControl = feedbackControl := by decide +kernel

theorem feedback_satisfiable : ∃ a,Models feedbackControl a :=
  ⟨fun v => ([1,3] : List Nat).contains v,models_checked (by decide +kernel)⟩

#eval let after := step feedbackControl
  (covers (guide feedbackControl) feedbackControl, after.map (fun t => t.2.length),
    covers (guide after) after,solveTables feedbackControl)

#eval (ProjectedScopeBoard.solve (tetrahedron false),solve (tetrahedron false),
  ProjectedScopeBoard.solve (tetrahedron true),solve (tetrahedron true))
#eval (ProjectedScopeBoard.attempt (projectedTetrahedron false),projectedAttempt (projectedTetrahedron false),
  ProjectedScopeBoard.attempt (projectedTetrahedron true),projectedAttempt (projectedTetrahedron true))
#eval (covers (ScopeAffineSamples.board pairControl) pairControl,covers (guide pairControl) pairControl,
  solveTables pairControl,solveTables rejectedAffine)

#print axioms projected_cycle_shape
#print axioms nonaffine_control
#print axioms feedback_arc_fixed
#print axioms feedback_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine
