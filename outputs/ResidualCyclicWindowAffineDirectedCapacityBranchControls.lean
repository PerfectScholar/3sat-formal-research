import ResidualCyclicWindowAffineDirectedCapacityBranchSolver
import ResidualCyclicWindowAffineDirectedCollectiveControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open Collective.Controls (choices withinClauses betweenClauses clique clique_impossible)

set_option maxRecDepth 17800
set_option maxHeartbeats 3700000

def gateRow (v : Nat) : AffineEquation Nat := ⟨(choices v).vars ++ [20],false⟩

def guarded (n : Nat) : State :=
  let vertices := List.range n
  (vertices.map gateRow,[(21,false),(20,false)] :: (vertices.flatMap withinClauses ++
    vertices.flatMap fun u => vertices.flatMap fun v => if u < v then betweenClauses u v else []))

def focus : Literal Nat := (21,true)

def denied : Clause Nat := [(21,true),(20,false)]

theorem guarded_width (n : Nat) :
    (guarded n).2.all AffineBinaryAbsorption.binary = true → ∀ r ∈ (guarded n).2,r.length ≤ 2 :=
  fun h r used => of_decide_eq_true (List.all_eq_true.mp h r used)

theorem denied_in_pool : denied ∈ threats (guarded 4) focus := by decide +kernel

theorem guarded_four_denied_impossible :
    ¬ ∃ a,(guarded 4).1.Holds a ∧ (guarded 4).2.eval a = true ∧ denied.eval a = false := by
  rintro ⟨a,board,body,off⟩
  have bits : a 21 = false ∧ a 20 = true := by
    simpa [denied,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using off
  apply clique_impossible
  refine ⟨a,?_,?_⟩
  · intro e used
    obtain ⟨v,inRange,rfl⟩ := List.mem_map.mp used
    have row := board (gateRow v) (List.mem_map_of_mem inRange)
    change (((choices v).vars ++ [20]).map a).sum = false at row
    change ((choices v).vars.map a).sum = true
    rw [List.map_append,List.sum_append,List.map_cons,bits.2] at row
    cases h : ((choices v).vars.map a).sum
    · simp [h,Bool.add_eq_xor] at row
    · rfl
  · exact (CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp body r (List.mem_cons_of_mem _ used)

def threeModel (v : Nat) : Bool := [1,5,9,20].contains v

theorem guarded_three_denied_sat :
    ∃ a,(guarded 3).1.Holds a ∧ (guarded 3).2.eval a = true ∧ denied.eval a = false :=
  ⟨threeModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel,by decide +kernel⟩

def pivotModel (v : Nat) : Bool := v == 21

theorem guarded_four_repaired_sat : Satisfiable (ShortRepair.fix (guarded 4) focus) :=
  ⟨pivotModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

def remainingEven : State := ([⟨[1,2],false⟩], [[(1,true)],[(2,false)]])

def evenModel (v : Nat) : Bool := v == 1

theorem even_relaxation_is_strict :
    (relaxed remainingEven).Satisfiable ∧ ¬ Satisfiable remainingEven := by
  refine ⟨⟨evenModel,by decide +kernel⟩,?_⟩
  rintro ⟨a,board,body⟩
  have one : a 1 = true := by
    have b := (CNF.eval_eq_true_iff ..).mp body [(1,true)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using b
  have two : a 2 = false := by
    have b := (CNF.eval_eq_true_iff ..).mp body [(2,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using b
  have row := board ⟨[1,2],false⟩ (by decide)
  change ([a 1,a 2] : List Bool).sum = false at row
  rw [one,two] at row
  contradiction

#print axioms denied_in_pool
#print axioms guarded_four_denied_impossible
#print axioms guarded_three_denied_sat
#print axioms guarded_four_repaired_sat
#print axioms even_relaxation_is_strict

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Controls
