import ResidualAffineBoundedOverlapNative

namespace CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.Controls

open Cslib.Logic.PL

def residual (positive : Bool) : CNF Nat :=
  [[(1,true),(2,true)],[(0,true),(3,false)],[(1,false),(4,false)],[(0,positive),(2,false)]]

def raw (positive : Bool) : CNF Nat :=
  AffineCertificate.rows (1,2,3,false) ++ AffineCertificate.rows (0,2,4,false) ++ residual positive

set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

theorem same_support :
    (raw false).map (List.map Prod.fst) = (raw true).map (List.map Prod.fst) := rfl

theorem raw_gain :
    AffineClauseBatch.solve (raw false) = none ∧ AffineClauseBatch.solve (raw true) = none ∧
      AffineClauseVolume.solve (AffineClauseBatch.body (raw true)).2 = none ∧
      decideCNF (raw false) = some false ∧ decideCNF (raw true) = some true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

def triangle (positive : Bool) : Query :=
  ([AffineCertificate.equation (0,1,2,false)], [[(0,true)],[(1,true)],[(2,positive)]])

def signature (q : Query) : List Nat × List Nat :=
  (q.2.map (weight 6 q.1), (pairs q.2).map fun p => pairWeight (q.1,p))

theorem triangle_weights (positive : Bool) :
    signature (triangle positive) = ([32,32,32],[16,16,16]) := by
  cases positive <;> decide +kernel

theorem same_pair_weights : signature (triangle false) = signature (triangle true) :=
  (triangle_weights false).trans (triangle_weights true).symm

theorem triple_changes_domain : shallow (triangle false) = true ∧ shallow (triangle true) = false ∧
    solve (triangle false) = some true ∧ solve (triangle true) = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem concurrent_unsat : ¬ AffineClauseVolume.Satisfiable (triangle true) := by
  rintro ⟨a,h,g⟩
  have pins : a 0 = true ∧ a 1 = true ∧ a 2 = true := by
    simpa [triangle,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_eq_true] using g
  have law := h (AffineCertificate.equation (0,1,2,false)) (by simp [triangle])
  simp [AffineCertificate.equation,AffineEquation.Holds,pins.1,pins.2.1,pins.2.2,Bool.add_eq_xor] at law

theorem pair_weights_do_not_decide :
    signature (triangle false) = signature (triangle true) ∧
      AffineClauseVolume.Satisfiable (triangle false) ∧ ¬ AffineClauseVolume.Satisfiable (triangle true) :=
  ⟨same_pair_weights,(solve_exact triple_changes_domain.2.2.1).mp rfl,concurrent_unsat⟩

def cube : CNF Nat := [false,true].flatMap fun x => [false,true].flatMap fun y =>
  [false,true].map fun z => [(0,x),(1,y),(2,z)]

def doubledCube : Query := ([],cube ++ cube)

theorem occurrence_bound_sharp : shallow doubledCube = true ∧
    (doubledCube.2.filter fun c => weight 3 doubledCube.1 c != 0).length = 16 := by
  refine ⟨?_,?_⟩ <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.Controls

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.Controls.raw_gain
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.Controls.pair_weights_do_not_decide
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.Controls.occurrence_bound_sharp
