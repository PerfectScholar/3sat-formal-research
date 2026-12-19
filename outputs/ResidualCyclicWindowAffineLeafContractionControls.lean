import ResidualCyclicWindowAffineLeafContractionSolver
import ResidualCyclicWindowAffineOneBitBranchControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open OneBitBranch.Controls (pair)
open Marginal.Controls (threeDirections)

set_option maxHeartbeats 5200000
set_option maxRecDepth 16500

def leftHub : List Nat := [0,1,2]
def rightHub : List Nat := [3,4,5]

def connections : Rows :=
  [⟨[0,6],false⟩,⟨[1,7],false⟩,⟨[2,5],false⟩,⟨[3,8],false⟩,⟨[4,9],false⟩]

def doubleHub (bad : Bool) : State :=
  (connections,pair 0 1 ++ pair 0 2 ++ pair 3 4 ++ pair 3 5 ++
    [[(6,false)],[(7,false)],[(8,bad)],[(9,false)]])

def replayStage (cap : Nat) (s : State) (n : Nat) : Stage :=
  (List.replicate n ()).foldl (fun stage _ => tick cap (XORSAT.labels s.1) stage) (initial s)

def chosen (s : State) (n : Nat) : Option (List Nat) :=
  (pick 0 (replayStage 0 s n).1).map Prod.fst

theorem two_initial_centers (bad : Bool) :
    ((OneBitBranch.book 0 (doubleHub bad)).filter (fun x => x.2.isNone)).length = 2 := by
  cases bad <;> decide +kernel

theorem late_hub (bad : Bool) :
    [0,1,2,3,4,5,6].map (chosen (doubleHub bad)) =
      [some [9],some [8],some [7],some [6],some rightHub,some leftHub,none] := by
  cases bad <;> decide +kernel

theorem hub_ranks_decrease (bad : Bool) :
    let s := doubleHub bad
    ([0,1,2,3,4,5,6].map fun k =>
      let rs := (replayStage 0 s k).1.1
      ((CutStream.cutRows rs leftHub).length,(CutStream.cutRows rs rightHub).length)) =
        [(3,3),(3,2),(3,1),(2,1),(1,1),(0,0),(0,0)] := by
  cases bad <;> decide +kernel

theorem all_clauses_retired (bad : Bool) : (close 0 (doubleHub bad)).1.2 = [] := by
  cases bad <;> decide +kernel

theorem doubleHub_sat : Satisfiable (doubleHub false) := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e he
  simp only [doubleHub,connections,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

theorem doubleHub_unsat : ¬ Satisfiable (doubleHub true) := by
  rintro ⟨a,board,body⟩
  have clause (r : Clause Nat) (hr : r ∈ (doubleHub true).2) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp body r hr
  have off : a 6 = false := by
    simpa [Clause.eval_cons,Literal.eval] using clause [(6,false)] (by simp [doubleHub,pair])
  have on : a 8 = true := by
    simpa [Clause.eval_cons,Literal.eval] using clause [(8,true)] (by simp [doubleHub,pair])
  have eqBit {x y : Nat} (he : (⟨[x,y],false⟩ : AffineRows.Eqn) ∈ connections) : a x = a y := by
    have law : a x + (a y + 0) = false := board _ he
    cases hx : a x <;> cases hy : a y <;> simp_all
  have a0 : a 0 = false := (eqBit (x := 0) (y := 6) (by simp [connections])).trans off
  have a3 : a 3 = true := (eqBit (x := 3) (y := 8) (by simp [connections])).trans on
  have left := clause [(0,true),(2,false)] (by simp [doubleHub,pair])
  have right := clause [(3,false),(5,true)] (by simp [doubleHub,pair])
  have a2 : a 2 = false := by simpa [Clause.eval_cons,Literal.eval,a0] using left
  have a5 : a 5 = true := by simpa [Clause.eval_cons,Literal.eval,a3] using right
  exact Bool.false_ne_true (a2.symm.trans ((eqBit (x := 2) (y := 5) (by simp [connections])).trans a5))

theorem three_directions_stops :
    (close 0 threeDirections).2 = true ∧ (close 0 threeDirections).1.2 = threeDirections.2 := by
  decide +kernel

#print axioms two_initial_centers
#print axioms late_hub
#print axioms hub_ranks_decrease
#print axioms all_clauses_retired
#print axioms doubleHub_sat
#print axioms doubleHub_unsat
#print axioms three_directions_stops

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction.Controls
