import ResidualHornSharedProductFactoredTransversalTriangleForestComponentPin
import ResidualHornSharedProductFactoredTransversalTriangleFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 38000
set_option maxHeartbeats 18000000

private def bridged : CNF Nat :=
  [[(1,true),(3,false),(7,true)],[(1,false),(2,true),(8,true)],[(2,false),(3,true),(9,true)],
   [(4,true),(6,false),(7,false)],[(4,false),(5,true),(10,true)],[(5,false),(6,true),(11,true)]]

theorem both_pins_share_the_partition_of_bridged_cycles :
    Components.solve bridged = none ∧
      (layout bridged 7).length = 3 ∧
      runLayout bridged 7 false (layout bridged 7) = some true ∧
      runLayout bridged 7 true (layout bridged 7) = some true ∧
      tryPin bridged 7 = some true ∧ solve bridged = some true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def clashes : CNF Nat :=
  [[(7,true),(7,true),(7,true)],[(7,false),(7,false),(7,false)]]

theorem incompatible_local_pin_requirements_reject :
    (piece clashes [1]).Satisfiable ∧ (piece clashes [2]).Satisfiable ∧
      (layout clashes 7).length = 3 ∧
      runLayout clashes 7 false (layout clashes 7) = some false ∧
      runLayout clashes 7 true (layout clashes 7) = some false ∧
      tryPin clashes 7 = some false :=
  ⟨⟨fun _ => true,rfl⟩,⟨fun _ => false,rfl⟩,rfl,rfl,rfl,rfl⟩

private def pairedCube : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,true),(3,true)],
   [(0,true),(2,false),(3,true)],[(0,false),(1,true),(2,false)],
   [(0,false),(1,false),(2,false)],[(0,true),(1,true),(3,false)],
   [(0,false),(2,true),(3,false)],[(0,true),(1,false),(3,false)]]

theorem paired_cube_remains_unresolved :
    Triangle.Fixed (encode pairedCube) ∧ solve pairedCube = none ∧ ¬ pairedCube.Satisfiable := by
  refine ⟨Triangle.encode_fixed (by decide +kernel),rfl,?_⟩
  rintro ⟨a,model⟩
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> cases w : a 3 <;>
    simp [pairedCube,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z,w] at model

theorem paired_cube_keeps_ternary_rows_after_every_tried_value :
    ∀ v ∈ pairedCube.distinctVars,∀ b : Bool,∃ r ∈ pairedCube.restrict v b,r.length = 3 := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin
