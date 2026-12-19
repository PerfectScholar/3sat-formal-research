import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def unitParallelGraphAt (rs : Ramps) (w a : Int) (vs : List JointPoint) : Option Bool :=
  let cap := parallelCap (headAffineLines rs w)
  let pv := parallelVectors a vs
  (cappedScoreRun cap pv).bind fun table=>
    let keys := table.map Prod.fst
    (boundedUnitFiberRun (((cap,keys),jointRadius pv+1),pv)).map (unitGraphCheck rs w a)

theorem unit_parallel_graph_at_exact {rs : Ramps} {w a : Int} {vs : List JointPoint} {o : Bool}
    (hit : unitParallelGraphAt rs w a vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let cap := parallelCap (headAffineLines rs w)
  let pv := parallelVectors a vs
  cases first : cappedScoreRun cap pv with
  | none => simp [unitParallelGraphAt,cap,pv,first] at hit
  | some table =>
    let ctx : UnitFiberBudget := ((cap,table.map Prod.fst),jointRadius pv+1)
    cases compressed : boundedUnitFiberRun (ctx,pv) with
    | none => simp [unitParallelGraphAt,cap,pv,first,ctx,compressed] at hit
    | some data =>
      have eq : unitGraphCheck rs w a data=o := by
        simpa [unitParallelGraphAt,cap,pv,first,ctx,compressed] using hit
      rw [← eq]
      exact unit_graph_check_exact compressed (capped_score_keys_cover first)

def unitParallelHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then firstHeadDecision (ls.map fun l=>unitParallelGraphAt rs w l.1 vs)
  else some false

theorem unit_parallel_head_graph_search_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : unitParallelHeadGraphSearch rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have e : firstHeadDecision (ls.map fun l=>unitParallelGraphAt rs w l.1 vs)=some o := by
      simpa [unitParallelHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_map.mp (first_head_decision_mem e)
    exact unit_parallel_graph_at_exact h
  · have eq : false=o := by simpa [unitParallelHeadGraphSearch,ls,cover] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def unitParallelHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  unitParallelHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem unit_parallel_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : unitParallelHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (unit_parallel_head_graph_search_exact hit).trans (head_graph_fit_exact unique)

theorem unit_parallel_controls :
    unitParallelHeadCheck [(20,1)] (1,-2) [(2,-4),(3,35)]=some true ∧
    unitParallelHeadCheck [(0,1)] (1,1) [(2,1)]=some false := by decide

#print axioms unit_parallel_graph_at_exact
#print axioms unit_parallel_head_graph_search_exact
#print axioms unit_parallel_head_check_exact
#print axioms unit_parallel_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
