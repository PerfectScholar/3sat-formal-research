import ResidualColourNeighbourhoodBoundaryNAEWeightedRelationClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Relations

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def driver : WeightedRow := ([(0,true),(1,true)],1)
def safeRows (n : Nat) : WeightedFormula :=
  (List.range n).map (fun i=>([(0,true),(1,true),(i+2,true)],2))

theorem safe_row_hazard (i : Nat) :
    Dominant.hazard 0 (1,true) ([(0,true),(1,true),(i+2,true)],2)=false := by
  unfold Dominant.hazard
  have taut : tautology (Dominant.replaceRow 0 (1,true) [(0,true),(1,true),(i+2,true)])=true := by
    apply List.any_eq_true.mpr
    refine ⟨(1,false),?_,?_⟩
    · simp [Dominant.replaceRow,Dominant.replaceLit]
    · simp [Dominant.replaceRow,Dominant.replaceLit,opposite]
  simp [taut]

theorem ignored_wide_family (n : Nat) :
    Dominant.danger 0 (1,true) (safeRows n)=0 ∧
      ((safeRows n).map Prod.snd).sum=2*(n:Int) := by
  have empty : (safeRows n).filter (Dominant.hazard 0 (1,true))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r rm
    obtain ⟨rm,yes⟩ := List.mem_filter.mp rm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp rm
    rw [safe_row_hazard] at yes
    contradiction
  rw [Dominant.danger,empty]
  simp [safeRows,List.map_map,Function.comp_def,List.map_const',List.sum_replicate,mul_comm]

def dominantNo : WeightedFormula :=
  [([(2,true),(1,false),(3,false)],2),
   ([(2,true),(3,false)],4),
   ([(5,false),(2,false),(4,false)],2),
   ([(1,false),(4,false)],1),
   ([(4,true),(5,true)],5),
   ([(1,false),(2,true)],2),
   ([(5,false),(3,false)],5),
   ([(3,true),(2,false)],3),
   ([(2,true),(3,false),(4,false)],2),
   ([(4,false),(3,false)],1)]

def dominantSat : WeightedFormula :=
  [([(2,false),(6,true),(4,false)],4),
   ([(7,false),(2,false)],5),
   ([(3,false),(4,false)],5),
   ([(6,true),(1,false)],1),
   ([(5,false),(6,true),(2,true)],2),
   ([(5,true),(4,false),(3,false)],3),
   ([(4,true),(7,true),(1,false)],3),
   ([(5,true),(4,true),(3,true)],5),
   ([(5,true),(3,false)],3),
   ([(4,false),(7,true),(2,true)],4)]

theorem dominant_no_control :
    Bounded.solveBounded 4 dominantNo 0=none ∧
    Opposed.solveOpposed 3 dominantNo 0=none ∧
    solveRelations 3 dominantNo 0=some false := by decide +kernel

theorem dominant_sat_control :
    Bounded.solveBounded 4 dominantSat 0=none ∧
    Opposed.solveOpposed 3 dominantSat 0=none ∧
    solveRelations 3 dominantSat 0=some true := by decide +kernel

#print axioms ignored_wide_family
#print axioms dominant_no_control
#print axioms dominant_sat_control

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Relations

