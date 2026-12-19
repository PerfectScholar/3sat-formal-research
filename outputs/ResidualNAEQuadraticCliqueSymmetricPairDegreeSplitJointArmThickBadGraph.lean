import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadBadIntervals
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberRangeQuery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def thickBadRanges (rs : Ramps) (w a : Int) (radius : Nat) (row : Int×List FieldInterval) : List ScoreRange :=
  row.2.flatMap fun p=>
    let range := erodedRange radius p
    headBadRanges rs w (a,row.1) range.1 range.2

def thickBadTableCheck (rs : Ramps) (w a : Int) (radius : Nat) (table : UnitFiberTable) : Option Bool :=
  mergeDecisions (table.flatMap fun row=>(thickBadRanges rs w a radius row).map fun p=>
    (thickFiberRangeQuery radius row.2 p.1 p.2).map Bool.not)

theorem thick_bad_range_result_exact {keys : List Int} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q lo hi : Int} {o : Bool}
    (hit : (thickFiberRangeQuery radius (radiusFiberList keys radius vs q) lo hi).map Bool.not=some o) :
    o=true↔¬∃ y,pointScore vs q y ∧ lo≤y ∧ y≤hi := by
  cases query : thickFiberRangeQuery radius (radiusFiberList keys radius vs q) lo hi with
  | none => simp [query] at hit
  | some b =>
    have exact := thick_fiber_range_query_exact cover query
    cases b <;> cases o <;> simp_all

theorem thick_bad_table_exact {rs : Ramps} {w a : Int} {radius : Nat} {vs : List JointPoint}
    {keys : List Int} (cover : ∀ q∈fieldValues ((parallelVectors a vs).map Prod.fst),q∈keys)
    {out : Bool} (hit : thickBadTableCheck rs w a radius (unitFiberRunRadius keys radius (parallelVectors a vs))=some out) :
    out=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  let table := unitFiberRunRadius keys radius pv
  let check := fun row : Int×List FieldInterval=>(thickBadRanges rs w a radius row).map fun p=>
    (thickFiberRangeQuery radius row.2 p.1 p.2).map Bool.not
  change mergeDecisions (table.flatMap check)=some out at hit
  have exactRange (row : Int×List FieldInterval) (mem : row∈table) {p : ScoreRange} {o : Bool}
      (decision : (thickFiberRangeQuery radius row.2 p.1 p.2).map Bool.not=some o) :
      o=true↔¬∃ y,pointScore pv row.1 y ∧ p.1≤y ∧ y≤p.2 := by
    rw [← unit_fiber_radius_row_lookup keys radius pv mem] at decision
    exact thick_bad_range_result_exact cover decision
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
    rw [← he] at hm actual
    have inRow : interval∈row.2 := by
      unfold radiusFiberList at hm
      rwa [unit_fiber_radius_row_lookup keys radius pv mem] at hm
    by_contra bad
    have mismatch : patchPairValue rs w p.1≠affineAt (a,row.1) p.1 := by simpa [affineAt,he,eq] using bad
    have ordered := radius_fiber_eroded_ordered keys radius pv hm
    obtain ⟨range,rangeMem,inside⟩ := (head_bad_ranges_exact ordered).mpr ⟨lo,hi,mismatch⟩
    have listed : range∈thickBadRanges rs w a radius row := List.mem_flatMap.mpr ⟨interval,inRow,rangeMem⟩
    have inChecks : (thickFiberRangeQuery radius row.2 range.1 range.2).map Bool.not∈table.flatMap check :=
      List.mem_flatMap.mpr ⟨row,mem,List.mem_map_of_mem listed⟩
    rw [yes] at hit
    have decision := merged_decisions_true hit _ inChecks
    have none := (exactRange row mem decision).mp rfl
    exact none ⟨p.1,actual,inside.1,inside.2⟩
  · intro fit
    cases out with
    | true => rfl
    | false =>
      obtain ⟨row,mem,h⟩ := List.mem_flatMap.mp (merged_decisions_false hit)
      obtain ⟨range,listed,negative⟩ := List.mem_map.mp h
      obtain ⟨interval,inRow,rangeMem⟩ := List.mem_flatMap.mp listed
      have hm : interval∈radiusFiberList keys radius pv row.1 := by
        unfold radiusFiberList
        rwa [unit_fiber_radius_row_lookup keys radius pv mem]
      have ordered := radius_fiber_eroded_ordered keys radius pv hm
      have none : ¬∃ y,pointScore pv row.1 y ∧ range.1≤y ∧ y≤range.2 := by
        rintro ⟨y,actual,lower,upper⟩
        have mismatch := ((head_bad_ranges_exact ordered).mp ⟨range,rangeMem,lower,upper⟩).2.2
        have original := (parallel_point_score a vs row.1 y).mp actual
        exact mismatch (fit (y,a*y+row.1) original)
      have contradiction := (exactRange row mem negative).mpr none
      contradiction

def thickBadParallelGraphAt (rs : Ramps) (w a : Int) (radius : Nat) (vs : List JointPoint) : Option Bool :=
  (thickGraphPrepare rs w a radius vs).bind (thickBadTableCheck rs w a radius)

theorem thick_bad_parallel_graph_at_exact {rs : Ramps} {w a : Int} {radius : Nat} {vs : List JointPoint} {out : Bool}
    (hit : thickBadParallelGraphAt rs w a radius vs=some out) : out=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  cases first : cappedScoreRun (parallelCap (headAffineLines rs w)) pv with
  | none => simp [thickBadParallelGraphAt,thickGraphPrepare,pv,first] at hit
  | some carrier =>
    let ctx : UnitFiberBudget := ((thickFiberCap rs,carrier.map Prod.fst),jointRadius pv+radius+1)
    cases compressed : boundedUnitFiberRunRadius ((ctx,radius),pv) with
    | none => simp [thickBadParallelGraphAt,thickGraphPrepare,pv,first,ctx,compressed] at hit
    | some table =>
      have eq : table=unitFiberRunRadius ctx.1.2 radius pv := bounded_unit_radius_sound compressed
      have result : thickBadTableCheck rs w a radius table=some out := by
        simpa [thickBadParallelGraphAt,thickGraphPrepare,pv,first,ctx,compressed] using hit
      rw [eq] at result
      exact thick_bad_table_exact (capped_score_keys_cover first) result

def thickBadHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then
    firstHeadDecision (ls.flatMap fun l=>(thickGraphRadii rs).map fun radius=>thickBadParallelGraphAt rs w l.1 radius vs)
  else some false

theorem thick_bad_head_graph_search_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {out : Bool}
    (hit : thickBadHeadGraphSearch rs w vs=some out) : out=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have eq : firstHeadDecision (ls.flatMap fun l=>(thickGraphRadii rs).map fun radius=>thickBadParallelGraphAt rs w l.1 radius vs)=some out := by
      simpa [thickBadHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_flatMap.mp (first_head_decision_mem eq)
    obtain ⟨radius,_,decision⟩ := List.mem_map.mp h
    exact thick_bad_parallel_graph_at_exact decision
  · have eq : false=out := by simpa [thickBadHeadGraphSearch,ls,cover] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def thickBadHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  thickBadHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem thick_bad_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : thickBadHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (thick_bad_head_graph_search_exact hit).trans (head_graph_fit_exact unique)

#print axioms thick_bad_range_result_exact
#print axioms thick_bad_table_exact
#print axioms thick_bad_parallel_graph_at_exact
#print axioms thick_bad_head_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
