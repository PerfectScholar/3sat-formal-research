import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitStart

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem unit_fiber_radius_valid (keys : List Int) (radius : Nat) (vs : List JointPoint) (q : Int) :
    intervalListValid 1 (unitFiberLookup (unitFiberRunRadius keys radius vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [unitFiberRunRadius,unitFiberStartRadius,unit_fiber_lookup_table]
    by_cases zero : q=0
    · subst q
      by_cases mem : (0:Int)∈keys <;> simp [mem,intervalListValid]
    · by_cases mem : q∈keys <;> simp [mem,zero,intervalListValid]
  | cons v vs ih =>
    rw [unitFiberRunRadius,unitFiberUpdate,unit_fiber_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      apply interval_normalize_valid
      intro p hp
      simp only [List.mem_append,shiftFieldIntervals,List.mem_map] at hp
      rcases hp with (m | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
      · exact (ih q).1 p m
      · have h := (ih (q-v.1)).1 a ha
        omega
      · have h := (ih (q+v.1)).1 a ha
        omega
    · simp [mem,intervalListValid]

theorem unit_fiber_radius_keys (keys : List Int) (radius : Nat) (vs : List JointPoint) :
    (unitFiberRunRadius keys radius vs).map Prod.fst=keys := by
  cases vs <;> simp [unitFiberRunRadius,unitFiberStartRadius,unitFiberUpdate,unitFiberTable,List.map_map,Function.comp_def]

theorem unit_fiber_radius_row_lookup (keys : List Int) (radius : Nat) (vs : List JointPoint)
    {row : Int×List FieldInterval} (mem : row∈unitFiberRunRadius keys radius vs) :
    unitFiberLookup (unitFiberRunRadius keys radius vs) row.1=row.2 := by
  cases vs <;> exact unit_fiber_table_row_lookup _ _ mem

#print axioms unit_fiber_radius_valid
#print axioms unit_fiber_radius_keys
#print axioms unit_fiber_radius_row_lookup

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

