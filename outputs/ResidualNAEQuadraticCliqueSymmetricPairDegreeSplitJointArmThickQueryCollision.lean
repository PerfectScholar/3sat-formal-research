import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberRangeQuery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

def thickCollisionLeft : List JointPoint := [(0,2),(0,3)]
def thickCollisionRight : List JointPoint := [(0,1),(0,4)]

theorem thick_query_collision :
    unitFiberRunRadius [0] 1 thickCollisionLeft=unitFiberRunRadius [0] 1 thickCollisionRight ∧
    thickCollisionLeft.length=thickCollisionRight.length ∧
    jointRadius thickCollisionLeft=jointRadius thickCollisionRight ∧
    pointScore thickCollisionLeft 0 2 ∧ ¬pointScore thickCollisionRight 0 2 := by
  unfold pointScore
  decide

theorem thick_table_point_decider_impossible :
    ¬∃ f : UnitFiberTable→Nat→Nat→Int→Int→Bool,
      ∀ vs : List JointPoint,
      (∀ q∈fieldValues (vs.map Prod.fst),q∈([0]:List Int)) →
      ∀ q x, f (unitFiberRunRadius [0] 1 vs) vs.length (jointRadius vs) q x=true↔pointScore vs q x := by
  rintro ⟨f,correct⟩
  have leftCover : ∀ q∈fieldValues (thickCollisionLeft.map Prod.fst),q∈([0]:List Int) := by
    simp [thickCollisionLeft,fieldValues,extend_values_mem]
  have rightCover : ∀ q∈fieldValues (thickCollisionRight.map Prod.fst),q∈([0]:List Int) := by
    simp [thickCollisionRight,fieldValues,extend_values_mem]
  obtain ⟨table,len,radius,yes,no⟩ := thick_query_collision
  have hit := (correct _ leftCover 0 2).mpr yes
  rw [table,len,radius] at hit
  exact no ((correct _ rightCover 0 2).mp hit)

#print axioms thick_query_collision
#print axioms thick_table_point_decider_impossible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
