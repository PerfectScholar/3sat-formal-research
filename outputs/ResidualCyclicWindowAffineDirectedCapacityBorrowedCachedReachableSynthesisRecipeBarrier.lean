import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableControls
import BinaryCoreBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.RecipeBarrier

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Borrowed.Controls (ban)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (restored gate pair proxy)

set_option maxRecDepth 18000
set_option maxHeartbeats 12500000

def anotherProxy : Clause Nat := [(16,true),(17,true)]

def frame : CNF Nat :=
  restored ++ [ban 16 0,ban 17 0,ban 16 4,ban 17 4,ban 16 17,ban 6 7]

def view : PinOracle := (GuardImplicationTable.build frame,gate)

def leftRepair (recipe second : Bool) : Plan :=
  let firstHost : Lit := (if recipe then 16 else 6,true)
  let lastHost : Lit := (if recipe then 17 else 7,true)
  let firstOutput : Lit := (if second then 2 else 1,true)
  (pair.1.1,((firstHost,firstOutput),(lastHost,(2,true))))

def rightRepair (second : Bool) : Plan :=
  (pair.2.1,(((6,true),(if second then 5 else 4,true)),((7,true),(5,true))))

def accepts (recipe x y : Bool) : Bool :=
  Reachable.together view (leftRepair recipe x) (rightRepair y)

theorem prepared_rows :
    (Cached.prepare view [proxy,anotherProxy,target pair.1,target pair.2]).2 =
      ([target pair.1,target pair.2],[proxy,anotherProxy]) :=
  by decide +kernel

theorem keeps_left_deletion (recipe x : Bool) :
    target (leftRepair recipe x) = target pair.1 ∧ dropped (leftRepair recipe x) = dropped pair.1 ∧
    witness (leftRepair recipe x) = (if recipe then anotherProxy else proxy) := by
  cases recipe <;> exact ⟨rfl,rfl,rfl⟩

theorem choices_locally_valid (recipe x y : Bool) :
    [leftRepair recipe x,rightRepair y].all (fun q =>
      [q.2.1,q.2.2].all fun m =>
        (remaining (target q) (dropped q)).contains m.2 &&
          Cached.stable view [target pair.1,target pair.2] (target q) (dropped q) m) = true :=
  by cases recipe <;> cases x <;> cases y <;> decide +kernel

theorem acceptance_table (recipe x y : Bool) :
    accepts recipe x y = (recipe || x || y) :=
  by cases recipe <;> cases x <;> cases y <;> decide +kernel

def reflects (a : Nat → Bool) : Prop := accepts (a 0) (a 1) (a 2) = true

theorem fixed_recipe_binary (recipe : Bool) (a : Nat → Bool) :
    accepts recipe (a 1) (a 2) = true ↔
      (CNF.eval a (if recipe then [] else [[(1,true),(2,true)]])) = true := by
  rw [acceptance_table]
  cases recipe <;> simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem recipe_can_be_eliminated (x y : Bool) : ∃ recipe, accepts recipe x y = true :=
  ⟨true,by simp [acceptance_table]⟩

/-- Even with auxiliary variables, a binary CNF cannot express this relation
while keeping the three chosen selector coordinates as exposed bits. -/
theorem no_binary_projection (f : CNF Nat) (thin : ∀ r ∈ f,r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects f [0,1,2] a ↔ reflects a := by
  intro represent
  let u (i : Nat) : Bool := i == 0
  let v (i : Nat) : Bool := i == 1
  let w (i : Nat) : Bool := i == 2
  have first : reflects u := by simp [reflects,acceptance_table,u]
  have second : reflects v := by simp [reflects,acceptance_table,v]
  have third : reflects w := by simp [reflects,acceptance_table,w]
  have joined := BinaryCoreSummary.projected_majority f [0,1,2] thin u v w
     ((represent _).mpr first) ((represent _).mpr second) ((represent _).mpr third)
  have projected := (represent _).mp joined
  simp [reflects,acceptance_table,u,v,w,BoundaryStates.majority] at projected

#print axioms prepared_rows
#print axioms keeps_left_deletion
#print axioms choices_locally_valid
#print axioms acceptance_table
#print axioms fixed_recipe_binary
#print axioms recipe_can_be_eliminated
#print axioms no_binary_projection

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.RecipeBarrier
