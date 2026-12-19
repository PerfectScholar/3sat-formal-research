import ResidualColourNeighbourhoodBoundaryNAEWeightedParityClosure
import ResidualNAEQuadraticParityCoreTraceNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def wide (f : WeightedFormula) : WeightedFormula :=
  f.filter (fun r=>decide (2<r.1.length))

def initial (f : WeightedFormula) : ParityCore.Capacities :=
  ParityCore.initial (TriangleLower.couplings f)

def trace (f : WeightedFormula) : ParityCore.Trace.State :=
  ParityCore.Trace.run (initial f)

theorem split_cost (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    2*cost f a=
      2*debit f+(ParityCore.cost (ParityCore.badPin a) (initial f):Int)+2*cost (wide f) a := by
  unfold initial
  rw [ParityCore.start_cost]
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have h := g r List.mem_cons_self
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    change 2*(penalty r.2 r.1 a+cost rs a)=_
    by_cases width : r.1.length=2
    · have e : r.1.isEmpty=false := by
        cases h : r.1 with
        | nil => simp [h] at width
        | cons l ls => rfl
      have d : debit (r::rs)=debit rs := by simp [debit,e]
      have c : TriangleLower.couplings (r::rs)=TriangleLower.encodeRow r::TriangleLower.couplings rs := by
        simp [TriangleLower.couplings,TriangleLower.isBinary,width]
      have w : wide (r::rs)=wide rs := by simp [wide,width]
      have eq := TriangleLower.row_defect r a h.1 h.2.2 width
      rw [d,c,w,List.map_cons,List.sum_cons,Int.natCast_add,eq]
      omega
    · have c : TriangleLower.couplings (r::rs)=TriangleLower.couplings rs := by
        simp [TriangleLower.couplings,TriangleLower.isBinary,width]
      rw [c]
      by_cases empty : r.1=[]
      · have d : debit (r::rs)=r.2+debit rs := by simp [debit,empty]
        have p : penalty r.2 r.1 a=r.2 := by simp [penalty,empty,Clause.eval_nil]
        have w : wide (r::rs)=wide rs := by simp [wide,empty]
        rw [d,p,w]
        omega
      · have big : 2<r.1.length := by
          rcases h.2.1 with e | e
          · contradiction
          · omega
        have d : debit (r::rs)=debit rs := by simp [debit,empty]
        have w : wide (r::rs)=r::wide rs := by simp [wide,big]
        rw [d,w]
        change 2*(penalty r.2 r.1 a+cost rs a)=
          2*debit rs+(((TriangleLower.couplings rs).map (Budget.defect a)).sum:Int)+
            2*(penalty r.2 r.1 a+cost (wide rs) a)
        omega

theorem exact_decomposition (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    2*cost f a=ParityAccount.scaledLower f+
      (ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2:Int)+
      (ParityCore.Trace.excess (ParityCore.badPin a) (trace f).2:Int)+2*cost (wide f) a := by
  have e := ParityCore.Trace.exact_surplus (initial f) a (ParityCore.initial_valid (TriangleLower.couplings f))
  have cast : (ParityCore.cost (ParityCore.badPin a) (initial f):Int)=
      ((ParityAccount.account f).1:Int)+
      (ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2:Int)+
      (ParityCore.Trace.excess (ParityCore.badPin a) (trace f).2:Int) := by exact_mod_cast e
  have split := split_cost f a g
  unfold ParityAccount.scaledLower
  omega

/-- At exact saturation, the accounted parity obstructions impose exact-one
    violation constraints, while the residual capacities and wide rows must
    contribute no additional cost. -/
theorem saturation_exact (f : WeightedFormula) (t : Int) (g : Good f)
    (atFloor : 2*t=ParityAccount.scaledLower f) :
    FeasibleAt f t↔∃ a,
      ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2=0 ∧
      (∀ e∈(trace f).2,ParityCore.Trace.badCount (ParityCore.badPin a) e.2=1) ∧
      cost (wide f) a=0 := by
  have admissible := ParityCore.Trace.run_admissible (initial f)
    (ParityCore.initial_valid (TriangleLower.couplings f))
  have nn : ∀ r∈wide f,0≤r.2 := fun r rm=>(g r (List.mem_filter.mp rm).1).2.2
  constructor
  · rintro ⟨a,paid⟩
    have eq := exact_decomposition f a g
    have wideNN := ThresholdRelation.cost_nonnegative (wide f) a nn
    have residualNN : (0:Int)≤(ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2:Int) := Int.natCast_nonneg _
    have excessNN : (0:Int)≤(ParityCore.Trace.excess (ParityCore.badPin a) (trace f).2:Int) := Int.natCast_nonneg _
    have rz : ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2=0 := by omega
    have ez : ParityCore.Trace.excess (ParityCore.badPin a) (trace f).2=0 := by omega
    exact ⟨a,rz,(ParityCore.Trace.excess_zero_iff a _ admissible).mp ez,by omega⟩
  · rintro ⟨a,residual,events,wideZero⟩
    have zero : ParityCore.Trace.excess (ParityCore.badPin a) (trace f).2=0 :=
      (ParityCore.Trace.excess_zero_iff a _ admissible).mpr events
    have eq := exact_decomposition f a g
    rw [residual,zero,wideZero] at eq
    exact ⟨a,by omega⟩

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev L := encPair N encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W

theorem trace_poly : ComputableInPolyTime trace Ws ParityCore.Trace.encState :=
  ParityCore.Trace.run_poly.comp (ParityCore.initial_poly.comp TriangleLower.couplings_poly)

theorem wide_poly : ComputableInPolyTime wide Ws Ws := by
  let test := binary_lt' (const 2) ((length_list_binary L).comp ((snd Ws W).fst'))
  exact filterWithInput (test:=fun (_ : WeightedFormula) r=>decide (2<r.1.length))
    (id' (encIn:=Ws)) test

#print axioms split_cost
#print axioms exact_decomposition
#print axioms saturation_exact
#print axioms trace_poly
#print axioms wide_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation
