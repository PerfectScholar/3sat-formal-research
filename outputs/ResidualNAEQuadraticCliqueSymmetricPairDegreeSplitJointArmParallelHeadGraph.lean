import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadAffineKnots
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def headGraphPoint (rs : Ramps) (w : Int) (l : AffineValue) (x : Int) : Bool :=
  patchPairValue rs w x==affineAt l x

def headGraphEnds (rs : Ramps) (w : Int) (l : AffineValue) (range : ScoreRange) : Bool :=
  headGraphPoint rs w l range.1 && headGraphPoint rs w l range.2

def headGraphHull (rs : Ramps) (w : Int) (l : AffineValue) (range : ScoreRange) : Bool :=
  headGraphEnds rs w l range &&
    (headKnots rs w).all (fun k=>if range.1≤k ∧ k≤range.2 then headGraphPoint rs w l k else true)

theorem head_graph_hull_sound {rs : Ramps} {w : Int} {l : AffineValue} {range : ScoreRange}
    (passed : headGraphHull rs w l range=true) :
    ∀ h,range.1≤h→h≤range.2→patchPairValue rs w h=affineAt l h := by
  simp only [headGraphHull,headGraphEnds,headGraphPoint,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at passed
  exact knot_line_complete (patchPairValue rs w) (headKnots rs w) range.1 range.2 l.1 l.2
    (fun a b h _ _ lo hi no=>head_difference_between_knots rs w a b h lo hi no)
    passed.1.1 passed.1.2 (fun k mem lo hi=>by simpa [lo,hi,affineAt] using passed.2 k mem)

def parallelGraphFiber (rs : Ramps) (w : Int) (l : AffineValue) (range : Option ScoreRange)
    (samples : FiberSamples) : Option Bool :=
  match samples with
  | some xs => some (xs.all (headGraphPoint rs w l))
  | none => match range with
    | none => some true
    | some r =>
      if headGraphHull rs w l r then some true
      else if headGraphEnds rs w l r then none else some false

theorem parallel_graph_fiber_exact {rs : Ramps} {w : Int} {l : AffineValue} {P : Int→Prop}
    {range : Option ScoreRange} {samples : FiberSamples} {cap : Nat}
    (bounds : RangeExact P range) (exactSamples : SamplesExact cap P samples) {o : Bool}
    (hit : parallelGraphFiber rs w l range samples=some o) :
    o=true ↔ ∀ x,P x→patchPairValue rs w x=affineAt l x := by
  cases samples with
  | some xs =>
    have eq : xs.all (headGraphPoint rs w l)=o := by simpa [parallelGraphFiber] using hit
    rw [← eq,List.all_eq_true]
    constructor
    · intro all x hx
      exact beq_iff_eq.mp (all x ((exactSamples.2.2 x).mpr hx))
    · intro fit x hx
      exact beq_iff_eq.mpr (fit x ((exactSamples.2.2 x).mp hx))
  | none =>
    cases range with
    | none =>
      have eq : true=o := by simpa [parallelGraphFiber] using hit
      rw [← eq]
      exact ⟨fun _ x hx=>False.elim (bounds x hx),fun _=>rfl⟩
    | some r =>
      by_cases hull : headGraphHull rs w l r=true
      · have eq : true=o := by simpa [parallelGraphFiber,hull] using hit
        rw [← eq]
        exact ⟨fun _ x hx=>head_graph_hull_sound hull x (bounds.2.2 x hx).1 (bounds.2.2 x hx).2,fun _=>rfl⟩
      · by_cases ends : headGraphEnds rs w l r=true
        · simp [parallelGraphFiber,hull,ends] at hit
        · have eq : false=o := by simpa [parallelGraphFiber,hull,ends] using hit
          rw [← eq]
          constructor
          · intro h
            contradiction
          · intro all
            exfalso
            apply ends
            simp [headGraphEnds,headGraphPoint,all r.1 bounds.1,all r.2 bounds.2.1]

def HeadGraphFits (rs : Ramps) (w : Int) (vs : List JointPoint) : Prop :=
  ∀ p∈jointSupport vs,patchPairValue rs w p.1=p.2

theorem head_graph_implies_cover {rs : Ramps} {w : Int} {vs : List JointPoint}
    (fit : HeadGraphFits rs w vs) : AffineLineCover (headAffineLines rs w) vs := by
  intro p hp
  obtain ⟨l,mem,eq⟩ := head_affine_line_exists rs w p.1
  exact ⟨l,mem,(fit p hp).symm.trans eq⟩

def parallelGraphAt (rs : Ramps) (w a : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  let pv := parallelVectors a vs
  (cappedScoreRun (parallelCap ls) pv).bind fun table=>
    let keys := table.map Prod.fst
    let samples := fiberSampleRun (parallelCap ls) keys pv
    mergeDecisions (table.map fun row=>parallelGraphFiber rs w (a,row.1) row.2 (fiberSampleLookup samples row.1))

theorem parallel_graph_at_exact {rs : Ramps} {w a : Int} {vs : List JointPoint} {o : Bool}
    (hit : parallelGraphAt rs w a vs=some o) :
    o=true ↔ HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  let pv := parallelVectors a vs
  cases first : cappedScoreRun (parallelCap ls) pv with
  | none => simp [parallelGraphAt,ls,pv,first] at hit
  | some table =>
    let keys := table.map Prod.fst
    let samples := fiberSampleRun (parallelCap ls) keys pv
    let localCheck (row : Int×Option ScoreRange) :=
      parallelGraphFiber rs w (a,row.1) row.2 (fiberSampleLookup samples row.1)
    have merged : mergeDecisions (table.map localCheck)=some o := by
      simpa [parallelGraphAt,ls,pv,first,keys,samples,localCheck] using hit
    have cover := capped_score_keys_cover first
    have exactRow (row : Int×Option ScoreRange) (mem : row∈table) {b : Bool}
        (decided : localCheck row=some b) : b=true ↔
        ∀ x,pointScore pv row.1 x→patchPairValue rs w x=affineAt (a,row.1) x := by
      have rng := capped_score_run_exact _ _ first row.1
      rw [capped_score_row_lookup _ _ first mem] at rng
      exact parallel_graph_fiber_exact rng (fiber_sample_run_exact (parallelCap ls) keys pv cover row.1) decided
    constructor
    · intro yes p hp
      let q := parallelValue a p
      have eq : a*p.1+q=p.2 := by unfold q parallelValue; ring
      have actual : pointScore pv q p.1 := by
        apply (parallel_point_score a vs q p.1).mpr
        rw [eq,Prod.eta]
        exact hp
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key _ _ first q (point_score_key pv actual)
      rw [yes] at merged
      have pass := merged_decisions_true merged _ (List.mem_map_of_mem mem)
      have fit := (exactRow row mem pass).mp rfl
      rw [← key] at actual
      have h := fit _ actual
      simpa only [affineAt,key,eq] using h
    · intro fit
      cases o with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merged)
        have localFit : ∀ x,pointScore pv row.1 x→patchPairValue rs w x=affineAt (a,row.1) x := by
          intro x hx
          change pointScore (parallelVectors a vs) row.1 x at hx
          have actual : (x,a*x+row.1)∈jointSupport vs := (parallel_point_score a vs row.1 x).mp hx
          change patchPairValue rs w x=a*x+row.1
          exact fit (x,a*x+row.1) actual
        have bad := (exactRow row mem negative).mpr localFit
        contradiction

def parallelHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then firstHeadDecision (ls.map fun l=>parallelGraphAt rs w l.1 vs)
  else some false

theorem parallel_head_graph_search_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : parallelHeadGraphSearch rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have e : firstHeadDecision (ls.map fun l=>parallelGraphAt rs w l.1 vs)=some o := by
      simpa [parallelHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_map.mp (first_head_decision_mem e)
    exact parallel_graph_at_exact h
  · have e : false=o := by simpa [parallelHeadGraphSearch,ls,cover] using hit
    rw [← e]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def parallelHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  parallelHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem head_graph_fit_exact {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) : HeadGraphFits rs d.2 (jointHeadVectors rs d bs)↔HeadFits rs d bs := by
  constructor
  · intro fit s valid
    have actual := actual_paired_point (fun w=>w) (fun w=>patchPairValue rs d.2 w) bs s valid
    rw [transformed_identity] at actual
    have point : (fieldRows bs s,derivativeField rs d bs s)∈jointSupport (jointHeadVectors rs d bs) := by
      rw [mem_joint_support]
      exact actual
    have eq := fit (fieldRows bs s,derivativeField rs d bs s) point
    change patchPairValue rs d.2 (fieldRows bs s)=derivativeField rs d bs s at eq
    unfold patchPairValue at eq
    omega
  · intro fit p hp
    obtain ⟨s,valid,hfield,hderiv⟩ := joint_head_point_realized rs d bs unique (mem_joint_support.mp hp)
    have e := fit s valid
    change patchPairValue rs d.2 p.1=p.2
    rw [hfield,hderiv]
    unfold patchPairValue
    omega

theorem parallel_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : parallelHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (parallel_head_graph_search_exact hit).trans (head_graph_fit_exact unique)

theorem parallel_head_controls :
    parallelHeadCheck [(20,1)] (1,-2) [(2,-4),(3,35)]=some true ∧
    parallelHeadCheck [(0,1)] (1,1) [(2,1)]=some false := by decide

#print axioms head_graph_hull_sound
#print axioms parallel_graph_fiber_exact
#print axioms parallel_graph_at_exact
#print axioms parallel_head_graph_search_exact
#print axioms parallel_head_check_exact
#print axioms parallel_head_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


