import ResidualCyclicWindowAffineDirectedUnitExchange

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open SharedAffineDenialReplay (condition survives)

set_option maxRecDepth 17500
set_option maxHeartbeats 3700000

private theorem opposite_true {a : Nat → Bool} {l : Literal Nat}
    (h : Literal.eval a l.negate = false) : Literal.eval a l = true := by
  rcases l with ⟨v,p⟩
  cases p <;> cases z : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]

private theorem force_old {x : Nat → Bool} {r known : Clause Nat}
    (off : Clause.eval x (r ++ known) = false) : r.eval x = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have bad := (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_append_left known used,value⟩
  exact Bool.false_ne_true (off.symm.trans bad)

theorem step_learns_binary {s : State} {r known : Clause Nat} {l : Literal Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (named : l.1 ∈ s.2.vars)
    (necessity : ∀ a,s.2.eval a = true → Clause.eval a (r ++ known) = false → Literal.eval a l = false) :
    l ∈ step (prepare s,r) known := by
  refine step_spec.mpr ⟨(GuardImplicationTable.vertices_mem s.2 l).mpr named,Or.inr ?_⟩
  apply Bool.or_eq_true_iff.mpr
  left
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro live
  obtain ⟨a,frame,denial⟩ := (GuardedPrivateEnvelope.possible_exact thin _).mp live
  have ⟨flip,old⟩ := Bool.or_eq_false_iff.mp denial
  exact Bool.false_ne_true ((necessity a frame old).symm.trans (opposite_true flip))

theorem step_learns_affine {s : State} {r known : Clause Nat} {l : Literal Nat}
    (named : l.1 ∈ s.2.vars)
    (cover : SharedAffineDenialReplay.Covers (Conditional.core s) (r ++ known))
    (necessity : ∀ a,(Conditional.core s).Holds a → Clause.eval a (r ++ known) = false →
      Literal.eval a l = false) :
    l ∈ step (prepare s,r) known := by
  refine step_spec.mpr ⟨(GuardImplicationTable.vertices_mem s.2 l).mpr named,Or.inr ?_⟩
  apply Bool.or_eq_true_iff.mpr
  right
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro live
  have checked : SharedAffineDenialReplay.Covers (Conditional.core s) [l.negate] :=
    labels_covered s fun t ht => (List.mem_singleton.mp ht).symm ▸ named
  obtain ⟨a,affine,old,one⟩ := (SharedAffineDenialReplay.survives_exact _ cover checked).mp live
  have flip : Literal.eval a l.negate = false := by simpa [Clause.eval_cons,Clause.eval_nil] using one
  exact Bool.false_ne_true ((necessity a affine old).symm.trans (opposite_true flip))

theorem close_contains_binary {s : State} {r : Clause Nat} {l : Literal Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (named : l.1 ∈ s.2.vars)
    (necessity : ∀ a,s.2.eval a = true → r.eval a = false → Literal.eval a l = false) :
    l ∈ close (prepare s,r) := by
  rw [← close_fixed (prepare s,r)]
  exact step_learns_binary thin named fun a frame all => necessity a frame (force_old all)

theorem search_of_binary_pins {s : State} {r pins : Clause Nat}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r)
    (named : ∀ l ∈ pins,l.1 ∈ s.2.vars)
    (byBinary : ∀ a,s.2.eval a = true → r.eval a = false → pins.eval a = false)
    (conflict : ¬ ∃ a,(Conditional.core s).Holds a ∧ pins.eval a = false) :
    search (prepare s) r = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have admitted : consistent (prepare s) (r ++ close (prepare s,r)) = true := by
    simpa [search] using no
  have both := Bool.and_eq_true_iff.mp admitted
  have on := (SharedAffineDenialReplay.survives_exact (Conditional.core s)
    (covered_step covered (close_sublist _))
    (by intro l h; contradiction : SharedAffineDenialReplay.Covers (Conditional.core s) [])).mp both.2
  obtain ⟨a,guide,denial,_⟩ := on
  apply conflict
  refine ⟨a,guide,Bool.eq_false_of_not_eq_true ?_⟩
  intro yes
  obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have forced (b : Nat → Bool) (h : s.2.eval b = true) (off : r.eval b = false) :
      Literal.eval b l = false := by
    apply Bool.eq_false_of_not_eq_true
    intro on
    exact Bool.false_ne_true ((byBinary b h off).symm.trans
      ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp on⟩))
  have inClose := close_contains_binary thin (named l used) forced
  exact Bool.false_ne_true (denial.symm.trans
    ((Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_append_right _ inClose,bit⟩))

#print axioms step_learns_binary
#print axioms step_learns_affine
#print axioms search_of_binary_pins

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange
