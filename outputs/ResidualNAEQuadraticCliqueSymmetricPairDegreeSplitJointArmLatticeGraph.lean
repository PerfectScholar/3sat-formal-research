import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticePacking
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitGraphEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def latticeGraphTableCheck (rs : Ramps) (w a : Int) (d b : Nat) (table : UnitFiberTable) : Bool :=
  table.all fun row=>
    let q := latticeKeyQuotient b row.1
    let r := latticeKeyResidue b row.1
    row.2.all fun p=>latticeHeadHull rs w (a,q) d r (p.1,p.2-1)

theorem lattice_graph_table_exact {rs : Ramps} {w a : Int} {d : Nat} (positive : 0<d)
    {vs : List JointPoint} {ctx : UnitFiberBudget} {table : UnitFiberTable}
    (hit : boundedUnitFiberRun (ctx,latticePackedVectors d (latticeRadius d (parallelVectors a vs))
      (parallelVectors a vs))=some table)
    (cover : ∀ q∈fieldValues ((latticePackedVectors d (latticeRadius d (parallelVectors a vs))
      (parallelVectors a vs)).map Prod.fst),q∈ctx.1.2) :
    latticeGraphTableCheck rs w a d (latticeRadius d (parallelVectors a vs)) table=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  let b := latticeRadius d pv
  let packed := latticePackedVectors d b pv
  have eq : table=unitFiberRun ctx.1.2 packed := bounded_unit_fiber_sound hit
  rw [eq]
  simp only [latticeGraphTableCheck,List.all_eq_true]
  constructor
  · intro passed p hp
    let q := parallelValue a p
    have read : a*p.1+q=p.2 := by unfold q parallelValue; ring
    have actual : pointScore pv q p.1 := by
      apply (parallel_point_score a vs q p.1).mpr
      rwa [read,Prod.eta]
    obtain ⟨k,x,encoded,qeq,heq⟩ := lattice_encoded_point d pv actual
    have key : k∈(unitFiberRun ctx.1.2 packed).map Prod.fst := by
      rw [unit_fiber_run_keys]
      exact cover k (point_score_key packed encoded)
    obtain ⟨row,mem,he⟩ := List.mem_map.mp key
    obtain ⟨interval,hm,bounds⟩ := (unit_fiber_points_in_row mem cover x).mpr (by rwa [he])
    have valid := unit_fiber_run_valid ctx.1.2 packed row.1
    rw [unit_fiber_run_row_lookup ctx.1.2 packed mem] at valid
    have width := valid.1 interval hm
    have pass := passed row mem interval hm
    have ordered : interval.1 ≤ interval.2-1 := by omega
    have hypothesis : latticeHeadHull rs w (a,latticeKeyQuotient b row.1) d (latticeKeyResidue b row.1)
        (interval.1,interval.2-1)=true := pass
    have h := (lattice_head_hull_exact (rs:=rs) (w:=w) (l:=(a,latticeKeyQuotient b row.1))
      (r:=latticeKeyResidue b row.1) (range:=(interval.1,interval.2-1)) positive ordered).mp hypothesis
      x bounds.1 (by have upper := bounds.2; omega)
    rw [he] at h
    change latticeKeyQuotient b k=q at qeq
    change latticeField d (latticeKeyResidue b k) x=p.1 at heq
    change patchPairValue rs w (latticeField d (latticeKeyResidue b k) x)=
      affineAt (a,latticeKeyQuotient b k) (latticeField d (latticeKeyResidue b k) x) at h
    simpa only [heq,qeq,affineAt,read] using h
  · intro fit row mem interval hm
    let q := latticeKeyQuotient b row.1
    let r := latticeKeyResidue b row.1
    have valid := unit_fiber_run_valid ctx.1.2 packed row.1
    rw [unit_fiber_run_row_lookup ctx.1.2 packed mem] at valid
    have width := valid.1 interval hm
    change latticeHeadHull rs w (a,q) d r (interval.1,interval.2-1)=true
    have ordered : interval.1 ≤ interval.2-1 := by omega
    apply (lattice_head_hull_exact (rs:=rs) (w:=w) (l:=(a,q)) (r:=r) (range:=(interval.1,interval.2-1)) positive ordered).mpr
    intro x lo hi
    have actual : pointScore packed row.1 x :=
      (unit_fiber_points_in_row mem cover x).mp ⟨interval,hm,lo,by omega⟩
    have decoded : pointScore pv q (latticeField d r x) := lattice_decoded_point d pv actual
    have original := (parallel_point_score a vs q (latticeField d r x)).mp decoded
    change patchPairValue rs w (latticeField d r x)=a*latticeField d r x+q
    exact fit (latticeField d r x,a*latticeField d r x+q) original

def latticeGraphCap (ls : List AffineValue) (vs : List JointPoint) : Nat :=
  parallelCap ls*(2*vs.length+1)^2

def latticeParallelGraphAt (rs : Ramps) (w a : Int) (d : Nat) (vs : List JointPoint) : Option Bool :=
  if d=0 then none else
    let cap := latticeGraphCap (headAffineLines rs w) vs
    let pv := parallelVectors a vs
    let b := latticeRadius d pv
    let packed := latticePackedVectors d b pv
    (cappedScoreRun cap packed).bind fun table=>
      let keys := table.map Prod.fst
      (boundedUnitFiberRun (((cap,keys),jointRadius packed+1),packed)).map (latticeGraphTableCheck rs w a d b)

theorem lattice_parallel_graph_at_exact {rs : Ramps} {w a : Int} {d : Nat} {vs : List JointPoint} {o : Bool}
    (hit : latticeParallelGraphAt rs w a d vs=some o) : o=true↔HeadGraphFits rs w vs := by
  by_cases zero : d=0
  · simp [latticeParallelGraphAt,zero] at hit
  · let cap := latticeGraphCap (headAffineLines rs w) vs
    let pv := parallelVectors a vs
    let b := latticeRadius d pv
    let packed := latticePackedVectors d b pv
    cases first : cappedScoreRun cap packed with
    | none => simp [latticeParallelGraphAt,zero,cap,pv,b,packed,first] at hit
    | some table =>
      let ctx : UnitFiberBudget := ((cap,table.map Prod.fst),jointRadius packed+1)
      cases compressed : boundedUnitFiberRun (ctx,packed) with
      | none => simp [latticeParallelGraphAt,zero,cap,pv,b,packed,first,ctx,compressed] at hit
      | some data =>
        have eq : latticeGraphTableCheck rs w a d b data=o := by
          simpa [latticeParallelGraphAt,zero,cap,pv,b,packed,first,ctx,compressed] using hit
        rw [← eq]
        exact lattice_graph_table_exact (Nat.pos_of_ne_zero zero) compressed (capped_score_keys_cover first)

def latticeScales (vs : List JointPoint) : List Nat := 1::vs.map (fun p=>p.1.natAbs)

def latticeParallelHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then
    firstHeadDecision (ls.flatMap fun l=>(latticeScales vs).map fun d=>latticeParallelGraphAt rs w l.1 d vs)
  else some false

theorem lattice_parallel_head_graph_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : latticeParallelHeadGraphSearch rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have eq : firstHeadDecision (ls.flatMap fun l=>(latticeScales vs).map fun d=>latticeParallelGraphAt rs w l.1 d vs)=some o := by
      simpa [latticeParallelHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_flatMap.mp (first_head_decision_mem eq)
    obtain ⟨d,_,decision⟩ := List.mem_map.mp h
    exact lattice_parallel_graph_at_exact decision
  · have eq : false=o := by simpa [latticeParallelHeadGraphSearch,ls,cover] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def latticeParallelHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  latticeParallelHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem lattice_parallel_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : latticeParallelHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (lattice_parallel_head_graph_exact hit).trans (head_graph_fit_exact unique)

theorem lattice_parallel_controls :
    latticeParallelHeadCheck [(20,1)] (1,-2) [(2,-4),(3,35)]=some true ∧
    latticeParallelHeadCheck [(0,1)] (1,1) [(2,1)]=some false := by decide

#print axioms lattice_graph_table_exact
#print axioms lattice_parallel_graph_at_exact
#print axioms lattice_parallel_head_graph_exact
#print axioms lattice_parallel_head_check_exact
#print axioms lattice_parallel_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

