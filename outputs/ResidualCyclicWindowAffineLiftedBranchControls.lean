import ResidualCyclicWindowAffineLiftedBranchSolver
import ResidualCyclicWindowAffineThreeBitBranchControls
import ResidualTernaryAuxiliaryLower

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open ThreeBitBranch.Controls (allButZero holeSide)
open Marginal.Controls (threeDirections)
open TernaryMixedRelation (points)

set_option maxHeartbeats 8500000
set_option maxRecDepth 18000

def info (s : State) (g : List Nat) : Option (Bool × Nat) :=
  (ThreeBitBranch.axes s.1 g).bind fun p =>
    (choose g p).map fun k =>
      let t := ThreeBitBranch.Encoding.admitted (ThreeBitBranch.replies 0 s g p)
      (k.2,(TernaryMixedRelation.Lift.compile k.1 (tableFor p t k)).1)

theorem inherited_hole_lifted :
    info allButZero holeSide = some (true,2) ∧
      (offer 0 allButZero holeSide).isSome = true := by
  decide +kernel

def widerHole : State :=
  ([⟨[0,6,7],true⟩,⟨[0,3,9],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩],allButZero.2)

theorem nonsingleton_hole_lifted :
    info widerHole holeSide = some (false,2) ∧
      (offer 0 widerHole holeSide).isSome = true := by
  decide +kernel

def sameClauseCount (bad : Bool) : State :=
  (threeDirections.1,
    [[(0,true),(1,true)],[(0,true),(2,true)],[(3,false)],[(3,true),(6,true)],
      [(6,false),(4,true)],[(6,false),(5,!bad)]])

theorem equal_clause_step (bad : Bool) :
    ThreeBitBranch.offer 0 (sameClauseCount bad) [0,1,2] = none ∧
    ((offer 0 (sameClauseCount bad) [0,1,2]).map fun s => (s.2.length,(BranchClosure.names s).length))
      = some (6,4) ∧ weight (sameClauseCount bad) = 13 := by
  cases bad <;> decide +kernel

theorem equal_clause_decides (bad : Bool) :
    LiftedBranch.solveResidual 0 (sameClauseCount bad) = some (!bad) := by
  cases bad <;> decide +kernel

theorem hole_cap_distinction : LiftedBranch.solveResidual 0 allButZero = none ∧
    ThreeBitBranch.solveResidual 1 allButZero = none ∧ LiftedBranch.solveResidual 1 allButZero = some true := by
  decide +kernel

def fixedBoundary (bad : Bool) : State :=
  (allButZero.1,allButZero.2.take 6 ++ [[(3,!bad)],[(3,bad),(4,!bad)],[(3,bad),(5,!bad)]])

theorem fixed_boundary_chooses_lift (bad : Bool) :
    ((pick 0 (fixedBoundary bad)).map fun s => (s.1.length,s.2.length,(BranchClosure.names s).length)) =
      some (1,if bad then 5 else 4,5) := by
  cases bad <;> decide +kernel

theorem fixed_boundary_decides (bad : Bool) : LiftedBranch.solveResidual 1 (fixedBoundary bad) = some (!bad) := by
  cases bad <;> decide +kernel

def doubled : State :=
  let s := sameClauseCount false
  let offset := fun n : Nat => n + 20
  (s.1 ++ s.1.map (fun e => ⟨e.vars.map offset,e.rhs⟩),
    s.2 ++ s.2.map (fun r => r.map fun l => (offset l.1,l.2)))

theorem two_moves_before_stop :
    let first := tick 0 (BranchClosure.start doubled)
    let second := tick 0 first
    ([doubled,first.1,second.1].map fun s => (s.2.length,(BranchClosure.names s).length)) =
      [(12,14),(15,10),(18,6)] := by
  decide +kernel

open TernaryMixedRelation.Auxiliary (Vars OneMissing no_at_most_one_aux)

theorem zero_corner_needs_two_auxiliary_names {V : Type} [Subsingleton V]
    {es : AffineSystem (Vars V)} {f : CNF (Vars V)} (small : ∀ r ∈ f,r.length ≤ 2) :
    ¬ OneMissing es f (false,false,false) := no_at_most_one_aux small

#print axioms inherited_hole_lifted
#print axioms nonsingleton_hole_lifted
#print axioms equal_clause_step
#print axioms equal_clause_decides
#print axioms hole_cap_distinction
#print axioms fixed_boundary_chooses_lift
#print axioms fixed_boundary_decides
#print axioms two_moves_before_stop
#print axioms zero_corner_needs_two_auxiliary_names

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch.Controls
