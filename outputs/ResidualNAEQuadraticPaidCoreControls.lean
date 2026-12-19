import ResidualNAEQuadraticPaidCoreClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore.Controls

set_option maxHeartbeats 12000000
set_option maxRecDepth 35000

private def first : List Coupling :=
  [((0,5),1),((1,5),-1),((1,6),-1),((2,6),-1),((2,7),-1),
   ((3,7),-1),((3,8),-1),((4,8),-1),((4,9),-1),((0,9),-1)]

private def second (compatible : Bool) : List Coupling :=
  let changed : Int := if compatible then -1 else 1
  [((2,5),changed),((3,5),-1),((3,6),1),((4,6),changed),((4,7),-1),
   ((0,7),-1),((0,8),-1),((1,8),-1),((1,9),-1),((2,9),-1)]

def graph (compatible : Bool) : Energy := (-16,first ++ second compatible)

private def reports (compatible : Bool) :=
  let e := graph compatible
  let r := record (ParityCore.initial e.2)
  let groups := (tight (ParityCore.remainingSlack e r.1) r.2).map Prod.snd
  (r.1.1,r.1.2.length,groups.map List.length,
    (offers [] groups).map (List.length ∘ Prod.snd),
    (feedback e).map List.length,ParityCore.run e,run e)

#eval (reports true,reports false)

theorem later_cycle_changes_compatibility :
    ((reports true).2.2.2.1 = [1,1]) ∧ ((reports false).2.2.2.1 = [0,0]) := by
  decide +kernel

theorem shared_assignment_accepts :
    ParityCore.run (graph true) = none ∧ run (graph true) = some true := by
  decide +kernel

theorem incompatible_unique_choices_reject :
    ParityCore.run (graph false) = none ∧ run (graph false) = some false := by
  decide +kernel

#print axioms later_cycle_changes_compatibility
#print axioms shared_assignment_accepts
#print axioms incompatible_unique_choices_reject

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore.Controls
