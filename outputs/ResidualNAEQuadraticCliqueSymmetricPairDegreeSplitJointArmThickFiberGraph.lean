import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberWidth
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def thickGraphPrepare (rs : Ramps) (w a : Int) (radius : Nat) (vs : List JointPoint) : Option UnitFiberTable :=
  let pv := parallelVectors a vs
  (cappedScoreRun (parallelCap (headAffineLines rs w)) pv).bind fun carrier=>
    boundedUnitFiberRunRadius ((((thickFiberCap rs,carrier.map Prod.fst),jointRadius pv+radius+1),radius),pv)

def erodedRange (radius : Nat) (p : FieldInterval) : ScoreRange :=
  (p.1+(radius:Int),p.2-1-(radius:Int))

def thickGraphComponent (rs : Ramps) (w a q : Int) (radius : Nat) (p : FieldInterval) : Option Bool :=
  parallelGraphFiber rs w (a,q) (some (erodedRange radius p)) none

def thickGraphTableCheck (rs : Ramps) (w a : Int) (radius : Nat) (table : UnitFiberTable) : Option Bool :=
  mergeDecisions (table.flatMap fun row=>row.2.map fun p=>thickGraphComponent rs w a row.1 radius p)

theorem thick_graph_component_exact {rs : Ramps} {w a q : Int} {radius : Nat}
    {keys : List Int} {pv : List JointPoint} {p : FieldInterval}
    (cover : ∀ q∈fieldValues (pv.map Prod.fst),q∈keys) (mem : p∈radiusFiberList keys radius pv q)
    {o : Bool} (hit : thickGraphComponent rs w a q radius p=some o) :
    o=true↔∀ x,pointScore pv q x→(erodedRange radius p).1≤x→x≤(erodedRange radius p).2→
      patchPairValue rs w x=affineAt (a,q) x := by
  let lo := (erodedRange radius p).1
  let hi := (erodedRange radius p).2
  let P (x : Int) := pointScore pv q x ∧ lo≤x ∧ x≤hi
  have ordered : lo≤hi := radius_fiber_eroded_ordered keys radius pv mem
  have endpoints := radius_fiber_endpoints_actual keys radius pv cover mem
  have exactRange : RangeExact P (some (lo,hi)) :=
    ⟨⟨endpoints.1,le_rfl,ordered⟩,⟨endpoints.2,ordered,le_rfl⟩,fun _ h=>h.2⟩
  have samples : SamplesExact 0 P none := by
    exact ⟨[lo],by simp,by simp,by intro x hx; simp at hx; subst x; exact exactRange.1⟩
  have e := parallel_graph_fiber_exact exactRange samples hit
  change (o=true ↔ ∀ x, P x→patchPairValue rs w x=affineAt (a,q) x) at e
  constructor
  · intro yes x actual lower upper
    exact e.mp yes x ⟨actual,lower,upper⟩
  · intro all
    exact e.mpr (fun x hx=>all x hx.1 hx.2.1 hx.2.2)

theorem thick_graph_table_exact {rs : Ramps} {w a : Int} {radius : Nat} {vs : List JointPoint}
    {keys : List Int} (cover : ∀ q∈fieldValues ((parallelVectors a vs).map Prod.fst),q∈keys)
    {out : Bool} (hit : thickGraphTableCheck rs w a radius (unitFiberRunRadius keys radius (parallelVectors a vs))=some out) :
    out=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  let table := unitFiberRunRadius keys radius pv
  let check := fun row : Int×List FieldInterval=>row.2.map fun p=>thickGraphComponent rs w a row.1 radius p
  change mergeDecisions (table.flatMap check)=some out at hit
  constructor
  · intro yes p hp
    let q := parallelValue a p
    have eq : a*p.1+q=p.2 := by unfold q parallelValue; ring
    have actual : pointScore pv q p.1 := by
      apply (parallel_point_score a vs q p.1).mpr
      rwa [eq,Prod.eta]
    have key : q∈table.map Prod.fst := by
      unfold table
      rw [unit_fiber_radius_keys]
      exact cover q (point_score_key pv actual)
    obtain ⟨row,mem,he⟩ := List.mem_map.mp key
    obtain ⟨interval,hm,lo,hi⟩ := radius_fiber_contains_actual keys radius pv cover actual
    rw [← he] at hm
    have inRow : interval∈row.2 := by
      unfold radiusFiberList at hm
      rwa [unit_fiber_radius_row_lookup keys radius pv mem] at hm
    have inChecks : thickGraphComponent rs w a row.1 radius interval∈table.flatMap check :=
      List.mem_flatMap.mpr ⟨row,mem,List.mem_map_of_mem inRow⟩
    rw [yes] at hit
    have decision := merged_decisions_true hit _ inChecks
    have all := (thick_graph_component_exact cover hm decision).mp rfl
    rw [← he] at actual
    have h := all p.1 actual lo hi
    simpa only [affineAt,he,eq] using h
  · intro fit
    cases out with
    | true => rfl
    | false =>
      obtain ⟨row,mem,h⟩ := List.mem_flatMap.mp (merged_decisions_false hit)
      obtain ⟨interval,inRow,negative⟩ := List.mem_map.mp h
      have actualInterval : interval∈radiusFiberList keys radius pv row.1 := by
        unfold radiusFiberList
        rwa [unit_fiber_radius_row_lookup keys radius pv mem]
      have localFit : ∀ x,pointScore pv row.1 x→(erodedRange radius interval).1≤x→x≤(erodedRange radius interval).2→
          patchPairValue rs w x=affineAt (a,row.1) x := by
        intro x actual _ _
        have original : (x,a*x+row.1)∈jointSupport vs := (parallel_point_score a vs row.1 x).mp actual
        exact fit (x,a*x+row.1) original
      have bad := (thick_graph_component_exact cover actualInterval negative).mpr localFit
      contradiction

def thickParallelGraphAt (rs : Ramps) (w a : Int) (radius : Nat) (vs : List JointPoint) : Option Bool :=
  (thickGraphPrepare rs w a radius vs).bind (thickGraphTableCheck rs w a radius)

theorem thick_parallel_graph_at_exact {rs : Ramps} {w a : Int} {radius : Nat} {vs : List JointPoint} {out : Bool}
    (hit : thickParallelGraphAt rs w a radius vs=some out) : out=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  cases first : cappedScoreRun (parallelCap (headAffineLines rs w)) pv with
  | none => simp [thickParallelGraphAt,thickGraphPrepare,pv,first] at hit
  | some carrier =>
    let ctx : UnitFiberBudget := ((thickFiberCap rs,carrier.map Prod.fst),jointRadius pv+radius+1)
    cases compressed : boundedUnitFiberRunRadius ((ctx,radius),pv) with
    | none => simp [thickParallelGraphAt,thickGraphPrepare,pv,first,ctx,compressed] at hit
    | some table =>
      have eq : table=unitFiberRunRadius ctx.1.2 radius pv := bounded_unit_radius_sound compressed
      have result : thickGraphTableCheck rs w a radius table=some out := by
        simpa [thickParallelGraphAt,thickGraphPrepare,pv,first,ctx,compressed] using hit
      rw [eq] at result
      exact thick_graph_table_exact (capped_score_keys_cover first) result

theorem thick_graph_prepare_complete {rs : Ramps} {d : Nat×Int} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (lineCover : AffineLineCover (headAffineLines rs d.2) (jointHeadVectors rs d bs)) :
    ∃ l∈headAffineLines rs d.2,∃ table,
      thickGraphPrepare rs d.2 l.1 r.1 (jointHeadVectors rs d bs)=some table := by
  obtain ⟨l,mem,bound⟩ := affine_cover_parallel_width lineCover
  refine ⟨l,mem,?_⟩
  let pv := parallelVectors l.1 (jointHeadVectors rs d bs)
  obtain ⟨carrier,first⟩ := capped_score_run_complete _ pv bound
  have subset : ∀ x∈fieldValues (pv.map Prod.snd),x∈fieldValues (bs.map Prod.snd) := by
    have keys : pv.map Prod.snd=bs.map Prod.snd := by
      simp [pv,parallelVectors,jointHeadVectors,List.map_map,Function.comp_def]
    rw [keys]
    exact fun _ h=>h
  have ready := bounded_thick_fiber_complete hr positive fit unique (carrier.map Prod.fst) pv
    (capped_score_keys_cover first) subset
  refine ⟨unitFiberRunRadius (carrier.map Prod.fst) r.1 pv,?_⟩
  change cappedScoreRun (parallelCap (headAffineLines rs d.2)) pv=some carrier at first
  change (cappedScoreRun (parallelCap (headAffineLines rs d.2)) pv).bind (fun tab=>
      boundedUnitFiberRunRadius ((((thickFiberCap rs,tab.map Prod.fst),jointRadius pv+r.1+1),r.1),pv))=_
  rw [first]
  exact ready

def thickGraphRadii (rs : Ramps) : List Nat := 1::rs.map Prod.fst

def thickParallelHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then
    firstHeadDecision (ls.flatMap fun l=>(thickGraphRadii rs).map fun radius=>thickParallelGraphAt rs w l.1 radius vs)
  else some false

theorem thick_parallel_head_graph_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : thickParallelHeadGraphSearch rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have eq : firstHeadDecision (ls.flatMap fun l=>(thickGraphRadii rs).map fun radius=>thickParallelGraphAt rs w l.1 radius vs)=some o := by
      simpa [thickParallelHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_flatMap.mp (first_head_decision_mem eq)
    obtain ⟨radius,_,decision⟩ := List.mem_map.mp h
    exact thick_parallel_graph_at_exact decision
  · have eq : false=o := by simpa [thickParallelHeadGraphSearch,ls,cover] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def thickParallelHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  thickParallelHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem thick_parallel_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : thickParallelHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (thick_parallel_head_graph_exact hit).trans (head_graph_fit_exact unique)

#print axioms thick_graph_component_exact
#print axioms thick_parallel_graph_at_exact
#print axioms thick_graph_prepare_complete
#print axioms thick_parallel_head_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

