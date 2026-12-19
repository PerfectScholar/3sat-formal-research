import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseIntervalTable
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem lattice_graph_exact_unit_table {rs : Ramps} {w a : Int} {d : Nat} (positive : 0<d)
    {vs : List JointPoint} {table : UnitFiberTable}
    (exactTable : ExactUnitTable (latticePackedVectors d (latticeRadius d (parallelVectors a vs))
      (parallelVectors a vs)) table) :
    latticeGraphTableCheck rs w a d (latticeRadius d (parallelVectors a vs)) table=true↔HeadGraphFits rs w vs := by
  let pv := parallelVectors a vs
  let b := latticeRadius d pv
  let packed := latticePackedVectors d b pv
  simp only [latticeGraphTableCheck,List.all_eq_true]
  constructor
  · intro passed p hp
    let q := parallelValue a p
    have read : a*p.1+q=p.2 := by unfold q parallelValue; ring
    have actual : pointScore pv q p.1 := by
      apply (parallel_point_score a vs q p.1).mpr
      rwa [read,Prod.eta]
    obtain ⟨k,x,encoded,qeq,heq⟩ := lattice_encoded_point d pv actual
    have key : k∈table.map Prod.fst := exactTable.1 k (point_score_key packed encoded)
    obtain ⟨row,mem,he⟩ := List.mem_map.mp key
    obtain ⟨valid,represented⟩ := exactTable.2 row mem
    have point : pointScore packed row.1 x := by rwa [he]
    obtain ⟨interval,hm,bounds⟩ := (represented x).mpr point
    have width := valid.1 interval hm
    have ordered : interval.1 ≤ interval.2-1 := by omega
    have hypothesis : latticeHeadHull rs w (a,latticeKeyQuotient b row.1) d (latticeKeyResidue b row.1)
        (interval.1,interval.2-1)=true := passed row mem interval hm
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
    obtain ⟨valid,represented⟩ := exactTable.2 row mem
    have width := valid.1 interval hm
    change latticeHeadHull rs w (a,q) d r (interval.1,interval.2-1)=true
    have ordered : interval.1 ≤ interval.2-1 := by omega
    apply (lattice_head_hull_exact (rs:=rs) (w:=w) (l:=(a,q)) (r:=r) (range:=(interval.1,interval.2-1)) positive ordered).mpr
    intro x lo hi
    have actual : pointScore packed row.1 x := (represented x).mp ⟨interval,hm,lo,by omega⟩
    have decoded : pointScore pv q (latticeField d r x) := lattice_decoded_point d pv actual
    have original := (parallel_point_score a vs q (latticeField d r x)).mp decoded
    change patchPairValue rs w (latticeField d r x)=a*latticeField d r x+q
    exact fit (latticeField d r x,a*latticeField d r x+q) original

def partialDenseLatticeGraphAt (rs : Ramps) (w a : Int) (d : Nat) (vs : List JointPoint) : Option Bool :=
  if d=0 then none else
    let cap := latticeGraphCap (headAffineLines rs w) vs
    let pv := parallelVectors a vs
    let b := latticeRadius d pv
    let packed := latticePackedVectors d b pv
    (partialDenseIntervalTable cap packed).map (latticeGraphTableCheck rs w a d b)

theorem partial_dense_lattice_graph_at_exact {rs : Ramps} {w a : Int} {d : Nat} {vs : List JointPoint} {o : Bool}
    (hit : partialDenseLatticeGraphAt rs w a d vs=some o) : o=true↔HeadGraphFits rs w vs := by
  by_cases zero : d=0
  · simp [partialDenseLatticeGraphAt,zero] at hit
  · let cap := latticeGraphCap (headAffineLines rs w) vs
    let pv := parallelVectors a vs
    let b := latticeRadius d pv
    let packed := latticePackedVectors d b pv
    cases first : partialDenseIntervalTable cap packed with
    | none => simp [partialDenseLatticeGraphAt,zero,cap,pv,b,packed,first] at hit
    | some table =>
      have eq : latticeGraphTableCheck rs w a d b table=o := by
        simpa [partialDenseLatticeGraphAt,zero,cap,pv,b,packed,first] using hit
      rw [← eq]
      exact lattice_graph_exact_unit_table (Nat.pos_of_ne_zero zero) (partial_dense_interval_table_exact first)

def enhancedLatticeGraphAt (rs : Ramps) (w a : Int) (d : Nat) (vs : List JointPoint) : Option Bool :=
  (partialDenseLatticeGraphAt rs w a d vs).orElse fun _=>latticeParallelGraphAt rs w a d vs

theorem enhanced_lattice_graph_at_exact {rs : Ramps} {w a : Int} {d : Nat} {vs : List JointPoint} {o : Bool}
    (hit : enhancedLatticeGraphAt rs w a d vs=some o) : o=true↔HeadGraphFits rs w vs := by
  cases h : partialDenseLatticeGraphAt rs w a d vs with
  | none =>
    exact lattice_parallel_graph_at_exact (by simpa [enhancedLatticeGraphAt,h] using hit)
  | some b =>
    have eq : b=o := by simpa [enhancedLatticeGraphAt,h] using hit
    rw [← eq]
    exact partial_dense_lattice_graph_at_exact h

def enhancedLatticeHeadGraphSearch (rs : Ramps) (w : Int) (vs : List JointPoint) : Option Bool :=
  let ls := headAffineLines rs w
  if parallelCoverCheck ls vs then
    firstHeadDecision (ls.flatMap fun l=>(latticeScales vs).map fun d=>enhancedLatticeGraphAt rs w l.1 d vs)
  else some false

theorem enhanced_lattice_head_graph_exact {rs : Ramps} {w : Int} {vs : List JointPoint} {o : Bool}
    (hit : enhancedLatticeHeadGraphSearch rs w vs=some o) : o=true↔HeadGraphFits rs w vs := by
  let ls := headAffineLines rs w
  by_cases cover : parallelCoverCheck ls vs=true
  · have eq : firstHeadDecision (ls.flatMap fun l=>(latticeScales vs).map fun d=>enhancedLatticeGraphAt rs w l.1 d vs)=some o := by
      simpa [enhancedLatticeHeadGraphSearch,ls,cover] using hit
    obtain ⟨l,_,h⟩ := List.mem_flatMap.mp (first_head_decision_mem eq)
    obtain ⟨d,_,decision⟩ := List.mem_map.mp h
    exact enhanced_lattice_graph_at_exact decision
  · have eq : false=o := by simpa [enhancedLatticeHeadGraphSearch,ls,cover] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      exact False.elim (cover ((parallel_cover_check_exact ls vs).mpr (head_graph_implies_cover fit)))

def enhancedLatticeHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  enhancedLatticeHeadGraphSearch rs d.2 (jointHeadVectors rs d bs)

theorem enhanced_lattice_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : enhancedLatticeHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  (enhanced_lattice_head_graph_exact hit).trans (head_graph_fit_exact unique)

theorem enhanced_lattice_head_controls :
    enhancedLatticeHeadCheck [(20,1)] (1,-2) [(2,-4),(3,35)]=some true ∧
    enhancedLatticeHeadCheck [(0,1)] (1,1) [(2,1)]=some false := by decide

#print axioms lattice_graph_exact_unit_table
#print axioms partial_dense_lattice_graph_at_exact
#print axioms enhanced_lattice_head_graph_exact
#print axioms enhanced_lattice_head_check_exact
#print axioms enhanced_lattice_head_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
