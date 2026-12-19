import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberBounded
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def unitGraphCheck (rs : Ramps) (w a : Int) (table : UnitFiberTable) : Bool :=
  table.all fun row=>row.2.all fun p=>headGraphHull rs w (a,row.1) (p.1,p.2-1)

theorem head_graph_hull_complete {rs : Ramps} {w : Int} {l : AffineValue} {range : ScoreRange}
    (ordered : range.1≤range.2)
    (fits : ∀ x,range.1≤x→x≤range.2→patchPairValue rs w x=affineAt l x) :
    headGraphHull rs w l range=true := by
  simp only [headGraphHull,headGraphEnds,headGraphPoint,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  refine ⟨⟨fits _ le_rfl ordered,fits _ ordered le_rfl⟩,?_⟩
  intro k _
  by_cases inside : range.1≤k ∧ k≤range.2
  · simp [inside,fits k inside.1 inside.2]
  · simp [inside]

theorem unit_graph_check_exact {rs : Ramps} {w a : Int} {vs : List JointPoint}
    {ctx : UnitFiberBudget} {table : UnitFiberTable}
    (hit : boundedUnitFiberRun (ctx,parallelVectors a vs)=some table)
    (cover : ∀ q∈fieldValues ((parallelVectors a vs).map Prod.fst),q∈ctx.1.2) :
    unitGraphCheck rs w a table=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  have eq : table=unitFiberRun ctx.1.2 pv := bounded_unit_fiber_sound hit
  rw [eq]
  simp only [unitGraphCheck,List.all_eq_true]
  constructor
  · intro passed p hp
    let q := parallelValue a p
    have read : a*p.1+q=p.2 := by unfold q parallelValue; ring
    have actual : pointScore pv q p.1 := by
      apply (parallel_point_score a vs q p.1).mpr
      rwa [read,Prod.eta]
    have key : q∈(unitFiberRun ctx.1.2 pv).map Prod.fst := by
      rw [unit_fiber_run_keys]
      exact cover q (point_score_key pv actual)
    obtain ⟨row,mem,he⟩ := List.mem_map.mp key
    obtain ⟨interval,hm,bounds⟩ := (unit_fiber_points_in_row mem cover p.1).mpr (by rwa [he])
    have good := passed row mem interval hm
    have h := head_graph_hull_sound good p.1 bounds.1 (by
      have upper := bounds.2
      omega)
    simpa only [affineAt,he,read] using h
  · intro fit row mem interval hm
    have valid := unit_fiber_run_valid ctx.1.2 pv row.1
    rw [unit_fiber_run_row_lookup ctx.1.2 pv mem] at valid
    have width := valid.1 interval hm
    apply head_graph_hull_complete (by omega)
    intro x lo hi
    have actual : pointScore pv row.1 x :=
      (unit_fiber_points_in_row mem cover x).mp ⟨interval,hm,lo,by omega⟩
    have point : (x,a*x+row.1)∈jointSupport vs := (parallel_point_score a vs row.1 x).mp actual
    exact fit (x,a*x+row.1) point

#print axioms head_graph_hull_complete
#print axioms unit_graph_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

