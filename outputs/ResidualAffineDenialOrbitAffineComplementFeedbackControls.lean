import ResidualAffineDenialOrbitAffineComplementControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineCoverLeaf (Query)
open CollectiveCover.Controls (cell point)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

def banks (conflict : Bool) : List Table :=
  [cell [[0],[3]] [false,false],cell [[0],[1]] [true,false],
    cell [[1],[2]] [true,false],cell [[0],[1],[if conflict then 2 else 5]] [true,true,true],
    cell [[2],[5]] [false,false]]

def raw (conflict : Bool) : CNF Nat :=
  [[(3,true),(4,true)],[(0,true),(3,true)],[(0,false),(1,true)],
    [(1,false),(2,true)],[(0,false),(1,false),((if conflict then 2 else 5),false)],
    [(2,true),(5,true)]]

def residual (conflict : Bool) : Query :=
  ([],TwoKernels.pinned point.1.2 point.2 :: (banks conflict).flatMap PeriodQuotient.render)

def traces (p : Input) : List Nat :=
  (List.range 4).map fun i => (((tick (names p))^[i]) (start p)).2.2.length

theorem separated_answers :
    AffineComplement.run (point,banks true) = none ∧ AffineComplement.run (point,banks false) = none ∧
    CollectiveCover.certified (point,banks true) = false ∧
    CollectiveCover.certified (point,banks false) = false ∧
    run (point,banks true) = some false ∧ run (point,banks false) = some true := by decide +kernel

theorem multiple_rounds :
    traces (point,banks true) = [5,4,3,1] ∧ traces (point,banks false) = [5,4,3,1] := by decide +kernel

def unrelated : Table := cell [[6],[7]] [false,false]

theorem partial_after_feedback :
    run (point,unrelated :: banks true) = some false ∧
      run (point,unrelated :: banks false) = none ∧
      (close (point,unrelated :: banks false)).2.2 = [unrelated] := by decide +kernel

theorem integrated_gain :
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkUsing true) (residual true)).2.length = 6 ∧
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkWith CollectiveCover.feedbackCheck) (residual true)).2.length = 5 ∧
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkWith CollectiveCover.feedbackCheck) (residual false)).2.length = 6 := by decide +kernel

#print axioms separated_answers
#print axioms multiple_rounds
#print axioms partial_after_feedback
#print axioms integrated_gain
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback.Controls
