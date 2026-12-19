import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseZeroKey
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitRadiusValid
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def ExactUnitTable (vs : List JointPoint) (table : UnitFiberTable) : Prop :=
  (∀ q∈fieldValues (vs.map Prod.fst),q∈table.map Prod.fst) ∧
  ∀ row∈table,intervalListValid 1 row.2 ∧ ∀ x,unitIntervalUnion row.2 x↔pointScore vs row.1 x

theorem partial_dense_keys_exact (vs : List JointPoint) (q : Int) :
    q∈fieldValues ((partialDenseZeroKeySummary vs).2.map Prod.fst)↔
      q∈fieldValues (vs.map Prod.fst) := by
  let rest := (partialDenseZeroKeySummary vs).2
  constructor
  · intro h
    obtain ⟨y,actual⟩ := point_score_first_surjective rest h
    have original := (partial_dense_zero_key_exact vs q y).mpr ⟨y,actual,by simp⟩
    exact point_score_key vs original
  · intro h
    obtain ⟨x,actual⟩ := point_score_first_surjective vs h
    obtain ⟨y,restHit,_⟩ := (partial_dense_zero_key_exact vs q x).mp actual
    exact point_score_key rest restHit

def partialDenseIntervalTable (cap : Nat) (vs : List JointPoint) : Option UnitFiberTable :=
  let summary := partialDenseZeroKeySummary vs
  (cappedScoreRun cap summary.2).bind fun carrier=>
    boundedUnitFiberRunRadius ((((cap,carrier.map Prod.fst),jointRadius vs+1),summary.1),summary.2)

theorem partial_dense_interval_table_exact {cap : Nat} {vs : List JointPoint} {table : UnitFiberTable}
    (hit : partialDenseIntervalTable cap vs=some table) : ExactUnitTable vs table := by
  let summary := partialDenseZeroKeySummary vs
  let rest := summary.2
  let radius := summary.1
  cases first : cappedScoreRun cap rest with
  | none => simp [partialDenseIntervalTable,summary,rest,first] at hit
  | some carrier =>
    let keys := carrier.map Prod.fst
    have h : boundedUnitFiberRunRadius ((((cap,keys),jointRadius vs+1),radius),rest)=some table := by
      simpa [partialDenseIntervalTable,summary,rest,radius,keys,first] using hit
    have eq : table=unitFiberRunRadius keys radius rest := bounded_unit_radius_sound h
    have cover : ∀ q∈fieldValues (rest.map Prod.fst),q∈keys := capped_score_keys_cover first
    constructor
    · intro q mem
      rw [eq,unit_fiber_radius_keys]
      exact cover q ((partial_dense_keys_exact vs q).mpr mem)
    · intro row mem
      have hm : row∈unitFiberRunRadius keys radius rest := by simpa [eq] using mem
      have lookup := unit_fiber_radius_row_lookup keys radius rest hm
      rw [← lookup]
      refine ⟨unit_fiber_radius_valid keys radius rest row.1,?_⟩
      intro x
      exact (unit_fiber_radius_exact keys radius rest cover row.1 x).trans (partial_dense_zero_key_exact vs row.1 x).symm

theorem partial_dense_interval_controls :
    (partialDenseIntervalTable 3 [(1,3),(0,16),(0,1),(0,8),(0,2),(0,4)]).map
      (fun table=>(table.length,table.all fun row=>row.2.length==1))=some (3,true) ∧
    partialDenseIntervalTable 2 [(1,3),(0,16),(0,1),(0,8),(0,2),(0,4)]=none := by decide
#print axioms partial_dense_keys_exact
#print axioms partial_dense_interval_table_exact
#print axioms partial_dense_interval_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

