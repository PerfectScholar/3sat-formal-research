import ResidualCyclicWindowAffineDirectedCapacityBorrowedTest

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.PinCachePreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Shared (compatible)

private theorem unit_binary {f : CNF Nat} (thin : Binary f) (p : Lit) :
    Binary (pinned f p) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | past
  · change 1 ≤ 2
    decide
  · exact thin _ past

theorem pair_realized {f : CNF Nat} (thin : Binary f) (x y : Lit) :
    compatible (GuardImplicationTable.build f) x y = true ↔
      ∃ a, f.eval a = true ∧ a x.1 = x.2 ∧ a y.1 = y.2 := by
  rw [compatible, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (GuardImplicationTable.precedes (GuardImplicationTable.build f) x y.negate = true) ↔ _
  rw [GuardImplicationTable.precedes_exact thin]
  constructor
  · intro denied
    by_contra no
    apply denied
    intro a body left
    exact (Literal.eval_eq_true_iff ..).mpr ((holds_negate a y).mpr fun right =>
      no ⟨a,body,(Literal.eval_eq_true_iff ..).mp left,right⟩)
  · rintro ⟨a,body,left,right⟩ implies
    exact (holds_negate a y).mp
      ((Literal.eval_eq_true_iff ..).mp (implies a body ((Literal.eval_eq_true_iff ..).mpr left))) right

theorem reuse_for_pin {f : CNF Nat} (thin : Binary f) (p x y : Lit) :
    compatible (GuardImplicationTable.build (pinned f p)) x y =
      Shared.check (GuardImplicationTable.build f) [p,x,y] := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_realized (unit_binary thin p), Shared.pairwise_extend thin, viable_exact thin]
  have unit (a : Nat → Bool) : (pinned f p).eval a = true ↔ a p.1 = p.2 ∧ f.eval a = true := by
    simp only [pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.and_eq_true,
      Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨a,pins,left,right⟩
    obtain ⟨on,body⟩ := (unit a).mp pins
    refine ⟨a,body,?_⟩
    intro l used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> assumption
  · rintro ⟨a,body,holds⟩
    exact ⟨a,(unit a).mpr ⟨holds p (by simp),body⟩,holds x (by simp),holds y (by simp)⟩

#print axioms reuse_for_pin

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.PinCachePreflight
