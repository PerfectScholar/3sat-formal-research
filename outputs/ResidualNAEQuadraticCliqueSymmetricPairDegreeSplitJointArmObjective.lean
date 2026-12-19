import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitManyArmSigned

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 2500000

def packetValue : Nat → Nat → Int
  | 0,k => -(k : Int)
  | n+1,k => packetValue n k+2*min 0 ((n+1 : Nat)-(k : Int))

theorem packet_active (n k : Nat) (h : n ≤ k) :
    packetValue n k = -(2*(n:Int)+1)*(k:Int)+(n:Int)*((n:Int)+1) := by
  induction n with
  | zero => simp [packetValue]
  | succ n ih =>
    have smaller : n ≤ k := by omega
    have low : ((n+1 : Nat):Int)-(k:Int) ≤ 0 := by omega
    rw [packetValue,ih smaller,min_eq_right low]
    push_cast
    ring

theorem packet_square (n k : Nat) (bound : k ≤ n) :
    packetValue n k = -(k:Int)^2 := by
  induction n with
  | zero =>
    have h : k=0 := by omega
    simp [packetValue,h]
  | succ n ih =>
    by_cases inside : k ≤ n
    · have high : 0 ≤ ((n+1 : Nat):Int)-(k:Int) := by omega
      rw [packetValue,ih inside,min_eq_left high]
      ring
    · have eq : k=n+1 := by omega
      subst k
      rw [packet_active _ _ (by omega)]
      ring

theorem packet_field_square (n : Nat) (h : Int) (bound : h.natAbs ≤ n) :
    packetValue n h.natAbs = -h^2 := by
  rw [packet_square n h.natAbs bound,Int.natCast_natAbs,sq_abs]

theorem paired_nonquadratic_projection (y z : Int) (hy : SpinValue y) (hz : SpinValue z) :
    projected 1 3 3 y z+projected 3 3 3 y z = -2*(y+z)^2 := by
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    norm_num [projected]

theorem paired_nonquadratic_controls :
    ¬ Closure 1 3 3 ∧ ¬ Closure 3 3 3 := by
  norm_num [Closure,f00,f10,f11,f1m]

theorem paired_joint_minimum (y z : Int) (hy : SpinValue y) (hz : SpinValue z) :
    (∀ x t : Int, SpinValue x → SpinValue t →
      -2*(y+z)^2 ≤ centerCost 1 3 3 x y z+centerCost 3 3 3 t y z) ∧
    (∃ x t : Int, SpinValue x ∧ SpinValue t ∧
      centerCost 1 3 3 x y z+centerCost 3 3 3 t y z = -2*(y+z)^2) := by
  have exact := paired_nonquadratic_projection y z hy hz
  constructor
  · intro x t hx ht
    have one := projected_lower 1 3 3 x y z hx
    have two := projected_lower 3 3 3 t y z ht
    omega
  · refine ⟨bestSpin 1 3 3 y z,bestSpin 3 3 3 y z,best_spin_value ..,best_spin_value ..,?_⟩
    rw [best_spin_exact,best_spin_exact,exact]

#print axioms packet_square
#print axioms packet_field_square
#print axioms paired_nonquadratic_projection
#print axioms paired_nonquadratic_controls
#print axioms paired_joint_minimum

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

