import ResidualColourNeighbourhoodBoundaryNAEWeightedBudgetClosure
import ResidualNAEQuadraticTriangleNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleLower

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar (Coupling encCoupling encKey)
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def encodePair (l q : Lit) (w : Int) : Coupling :=
  (if l.1≤q.1 then (l.1,q.1) else (q.1,l.1),if l.2==q.2 then w else -w)

def encodeRow (r : WeightedRow) : Coupling :=
  encodePair (r.1.getD 0 (0,false)) (r.1.getD 1 (0,false)) r.2

def isBinary (r : WeightedRow) : Bool := r.1.length==2

def couplings (f : WeightedFormula) : List Coupling :=
  (f.filter isBinary).map encodeRow

def pack (f : WeightedFormula) : List TrianglePacking.Triangle :=
  TrianglePacking.selected (couplings f)

theorem pair_abs (l q : Lit) (w : Int) :
    (encodePair l q w).2.natAbs=w.natAbs := by
  by_cases h : l.2=q.2 <;> simp [encodePair,h]

theorem row_abs (r : WeightedRow) : (encodeRow r).2.natAbs=r.2.natAbs :=
  pair_abs _ _ _

theorem pair_defect (l q : Lit) (w : Int) (a : Nat→Bool)
    (ne : l.1≠q.1) (nn : 0≤w) :
    (Budget.defect a (encodePair l q w):Int)=2*penalty w [l,q] a := by
  rcases l with ⟨x,s⟩
  rcases q with ⟨y,t⟩
  change x≠y at ne
  by_cases z : w=0
  · subst w
    simp [encodePair,Budget.defect,penalty]
  · have pos : 0<w := by omega
    have abs := Int.ofNat_natAbs_of_nonneg nn
    by_cases order : x≤y <;> cases s <;> cases t <;> cases xv : a x <;> cases yv : a y <;>
      simp [encodePair,order,Budget.defect,Budget.preferred,edgeBit,ne,Ne.symm ne,penalty,
        Clause.eval_cons,Clause.eval_nil,Literal.eval,xv,yv,pos,abs] <;> omega

theorem row_defect (r : WeightedRow) (a : Nat→Bool) (shape : (r.1.map Prod.fst).Nodup)
    (nn : 0≤r.2) (width : r.1.length=2) :
    (Budget.defect a (encodeRow r):Int)=2*penalty r.2 r.1 a := by
  rcases r with ⟨row,w⟩
  obtain _ | ⟨l,_ | ⟨q,_ | ⟨u,us⟩⟩⟩ := row
  · simp at width
  · simp at width
  · have ne : l.1≠q.1 := by simpa using shape
    exact pair_defect l q w a ne nn
  · simp at width

theorem member_coupling (f : WeightedFormula) (r : WeightedRow) (rm : r∈f) (width : r.1.length=2) :
    encodeRow r∈couplings f :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨rm,by simp [isBinary,width]⟩)

theorem pack_bound (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    2*debit f+(((couplings f).map (Budget.defect a)).sum:Int)≤2*cost f a := by
  induction f with
  | nil => simp [debit,couplings,cost]
  | cons r rs ih =>
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    have head := g r List.mem_cons_self
    have pnn := penalty_nonnegative head.2.2 r.1 a
    change _≤2*(penalty r.2 r.1 a+cost rs a)
    by_cases width : r.1.length=2
    · have e : r.1.isEmpty=false := by
        cases h : r.1 with
        | nil => simp [h] at width
        | cons l ls => rfl
      have d : debit (r::rs)=debit rs := by simp [debit,e]
      have c : couplings (r::rs)=encodeRow r::couplings rs := by simp [couplings,isBinary,width]
      have eq := row_defect r a head.1 head.2.2 width
      rw [d,c,List.map_cons,List.sum_cons,Int.natCast_add,eq]
      omega
    · have c : couplings (r::rs)=couplings rs := by simp [couplings,isBinary,width]
      rw [c]
      by_cases h : r.1=[]
      · have e : debit (r::rs)=r.2+debit rs := by simp [debit,h]
        have p : penalty r.2 r.1 a=r.2 := by simp [penalty,h,Clause.eval_nil]
        rw [e,p]
        omega
      · have e : debit (r::rs)=debit rs := by simp [debit,h]
        rw [e]
        omega

def scaledLower (f : WeightedFormula) : Int :=
  2*debit f+(TrianglePacking.baseline (pack f):Int)

theorem scaled_lower (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    scaledLower f≤2*cost f a := by
  have b := TrianglePacking.baseline_bound a (couplings f)
  have bi : (TrianglePacking.baseline (pack f):Int)≤(((couplings f).map (Budget.defect a)).sum:Int) := by
    exact_mod_cast b
  have s := pack_bound f a g
  unfold scaledLower
  omega

def conditionalDebit (ts : List TrianglePacking.Triangle) (r : WeightedRow) : Nat :=
  TrianglePacking.baseline ts+TrianglePacking.surcharge ts (encodeRow r)

theorem violated_lower (f : WeightedFormula) (r : WeightedRow) (a : Nat→Bool) (g : Good f)
    (rm : r∈f) (width : r.1.length=2) (bad : penalty r.2 r.1 a=r.2) :
    2*debit f+(conditionalDebit (pack f) r:Int)≤2*cost f a := by
  have row := row_defect r a (g r rm).1 (g r rm).2.2 width
  have abs := Int.ofNat_natAbs_of_nonneg (g r rm).2.2
  have missed : Budget.defect a (encodeRow r)=TrianglePacking.penalty (encodeRow r) := by
    rw [bad] at row
    unfold TrianglePacking.penalty
    rw [row_abs]
    exact_mod_cast (show (Budget.defect a (encodeRow r):Int)=((2*r.2.natAbs:Nat):Int) by
      rw [Int.natCast_mul,abs]
      simpa using row)
  have b := TrianglePacking.surcharge_bound a (member_coupling f r rm width) missed
  have bi : (conditionalDebit (pack f) r:Int)≤(((couplings f).map (Budget.defect a)).sum:Int) := by
    exact_mod_cast b
  have s := pack_bound f a g
  omega

#print axioms row_defect
#print axioms pack_bound
#print axioms scaled_lower
#print axioms violated_lower

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleLower
