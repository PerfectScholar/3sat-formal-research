import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.FiveCycleBarrier

open Cslib.Logic.PL
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def edge (x y : Nat) : WeightedRow := ([(x,true),(y,true)],1)

def cycle (b : Nat) : WeightedFormula :=
  [edge b (b+1),edge (b+1) (b+2),edge (b+2) (b+3),edge (b+3) (b+4),edge (b+4) b]

def cross : WeightedFormula :=
  [edge 0 6,edge 5 1,edge 1 7,edge 6 2,edge 2 8,edge 7 3,
   edge 3 9,edge 8 4,edge 4 5,edge 9 0]

def doubledCycle : WeightedFormula := cycle 0++cycle 5++cross

theorem cycle_lower (b : Nat) (a : Nat→Bool) : 1≤cost (cycle b) a := by
  cases h0 : a b <;> cases h1 : a (b+1) <;> cases h2 : a (b+2) <;>
    cases h3 : a (b+3) <;> cases h4 : a (b+4) <;>
    simp [cycle,edge,cost,penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2,h3,h4]

theorem doubled_lower (a : Nat→Bool) : 2≤cost doubledCycle a := by
  have left := cycle_lower 0 a
  have right := cycle_lower 5 a
  have nn : ∀ r∈cross,0≤r.2 := by
    intro r rm
    simp [cross,edge] at rm
    rcases rm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have low := ThresholdRelation.cost_nonnegative cross a nn
  rw [doubledCycle,weighted_cost_append,weighted_cost_append]
  omega

theorem doubled_no : ¬FeasibleAt doubledCycle 1 := by
  rintro ⟨a,h⟩
  have lower := doubled_lower a
  omega

theorem triangle_pending :
    TriangleLower.scaledLower doubledCycle=0 ∧
    TriangleClosure.solveTriangle 3 doubledCycle 1=none := by decide +kernel

#print axioms cycle_lower
#print axioms doubled_lower
#print axioms doubled_no
#print axioms triangle_pending

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.FiveCycleBarrier
