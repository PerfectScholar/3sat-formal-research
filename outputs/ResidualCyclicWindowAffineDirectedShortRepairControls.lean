import ResidualCyclicWindowAffineDirectedShortRepairRounds
import ResidualCyclicWindowAffineDirectedPortMaskFrozenCoreNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

def triangle : CNF Nat := [[(1,false),(2,false)],[(1,false),(3,false)],[(2,false),(3,false)]]

def wires (n : Nat) : XORSAT.System :=
  (List.range n).map fun i => ⟨[1,4+i],false⟩

def family (n : Nat) : State := (⟨[1,2,3],true⟩ :: wires n,triangle)

def oldModel (n : Nat) (v : Nat) : Bool := v == 1 || decide (4 ≤ v ∧ v < 4+n)

def liftMask (n : Nat) (v : Nat) : Bool := v == 2 || oldModel n v

def move : Move := ((1,false),2)

theorem family_width (n : Nat) : ∀ r ∈ (family n).2,r.length ≤ 2 := by
  intro r used
  simp only [family,triangle,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

theorem triangle_vars (v : Nat) : v ∈ triangle.vars ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
  simp [triangle,CNF.vars,or_left_comm,or_comm]

private theorem old_hidden {n i : Nat} (hi : i < n) : oldModel n (4+i) = true := by
  have ok : 4 ≤ 4+i ∧ 4+i < 4+n := by omega
  simp [oldModel,ok]

private theorem mask_hidden {n i : Nat} (hi : i < n) : liftMask n (4+i) = true := by
  simp [liftMask,old_hidden hi]

theorem family_model (n : Nat) : Satisfiable (family n) := by
  refine ⟨oldModel n,?_ ,by simp [family,triangle,oldModel,CNF.eval_cons,Clause.eval_cons,Literal.eval]⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | wire
  · simp [AffineEquation.Holds,oldModel,Bool.add_eq_xor,Bool.zero_eq_false]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp wire
    have bit := old_hidden (List.mem_range.mp hi)
    have pivotBit : oldModel n 1 = true := by simp [oldModel]
    change ([oldModel n 1,oldModel n (4+i)] : List Bool).sum = false
    rw [pivotBit,bit]
    rfl

theorem lift_mask (n : Nat) : (PortSymmetry.Repair.Homogeneous.directions (family n).1).Holds (liftMask n) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  rcases List.mem_cons.mp hr with rfl | wire
  · simp [GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow,
      AffineEquation.Holds,liftMask,oldModel,Bool.add_eq_xor,Bool.zero_eq_false]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp wire
    have bit := mask_hidden (List.mem_range.mp hi)
    have pivotBit : liftMask n 1 = true := by simp [liftMask,oldModel]
    change ([liftMask n 1,liftMask n (4+i)] : List Bool).sum = false
    rw [pivotBit,bit]
    rfl

theorem visible_pair (n : Nat) : Repair.homogeneous (project (family n)) (support move) = true := by
  obtain ⟨a,affine,_⟩ := family_model n
  apply (short_direction_exact ⟨a,affine⟩ (support move)).mpr
  refine ⟨liftMask n,lift_mask n,fun v hv => ?_⟩
  change v ∈ triangle.vars at hv
  rcases (triangle_vars v).mp hv with rfl | rfl | rfl <;> simp [liftMask,oldModel,support,move]

theorem every_lift_changes {n i : Nat} (hi : i < n) {d : Nat → Bool}
    (valid : (PortSymmetry.Repair.Homogeneous.directions (family n).1).Holds d)
    (start : d 1 = true) : d (4+i) = true := by
  have listed : (⟨[1,4+i],false⟩ : AffineRows.Eqn) ∈ (family n).1 := List.mem_cons_of_mem _
    (List.mem_map_of_mem (List.mem_range.mpr hi))
  have read := valid _ (List.mem_map_of_mem listed)
  change ([d 1,d (4+i)] : List Bool).sum = false at read
  rw [start] at read
  cases bit : d (4+i) <;> simp_all [Bool.add_eq_xor]

theorem raw_pair_fails {n : Nat} (positive : 0 < n) :
    Repair.homogeneous (family n).1 (support move) = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  have moved := every_lift_changes (i := 0) positive ((Repair.homogeneous_exact ..).mp good) (by rfl)
  exact Bool.false_ne_true moved

theorem triangle_moves :
    transports (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build triangle)
      triangle move = true := by
  apply (transports_exact (family_width 0) move).mpr
  intro a before one
  change a 1 = true at one
  have notTwo : a 2 = false := by
    have h := (CNF.eval_eq_true_iff ..).mp before [(1,false),(2,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,one] using h
  have notThree : a 3 = false := by
    have h := (CNF.eval_eq_true_iff ..).mp before [(1,false),(3,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,one] using h
  change triangle.eval (Repair.shift (support move) a) = true
  simp [triangle,Repair.shift,support,move,CNF.eval_cons,Clause.eval_cons,Literal.eval,
    one,notTwo,notThree,Bool.add_eq_xor]

theorem projected_pair_eliminates (n : Nat) :
    eligible (prepare (family n)) move = true ∧ Satisfiable (fix (family n) move.1) := by
  have a : (family n).2.distinctVars.contains 1 = true :=
    List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr ((triangle_vars 1).mpr (Or.inl rfl)))
  have b : (family n).2.distinctVars.contains 2 = true :=
    List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr ((triangle_vars 2).mpr (Or.inr (Or.inl rfl))))
  have ready : eligible (prepare (family n)) move = true := by
    change (( ((family n).2.distinctVars.contains 1 && (family n).2.distinctVars.contains 2) &&
      Repair.homogeneous (project (family n)) (support move)) &&
      transports (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build triangle) triangle move) = true
    rw [a,b,visible_pair n,triangle_moves]
    rfl
  exact ⟨ready,(fix_exact (family_width n) ready).mpr (family_model n)⟩

def cycleState : State :=
  ([⟨[1,2],false⟩,⟨[2,3],false⟩],triangle)

#print axioms visible_pair
#print axioms every_lift_changes
#print axioms raw_pair_fails
#print axioms projected_pair_eliminates

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair.Controls
