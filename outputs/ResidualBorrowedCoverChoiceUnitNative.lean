import ResidualBorrowedCoverChoice
import ResidualProbeNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encList N
private abbrev U := encPair R F

attribute [local irreducible] CNF.findUnit? CNF.restrict in
private theorem trail_step_poly : ComputableInPolyTime trailStep U U := by
  let row := snd U L
  let before := fst U L
  let trail := cons' row before.fst'
  let after := TwoTerminal.restrict_poly.comp (before.snd'.prod row)
  have runner := optionElimWithInput
    (body := fun (p : Clause' × Rows) (l : Literal Nat) => (l :: p.1,p.2.restrict l.1 l.2))
    (CanonicalResidual.Probe.findUnit_poly.comp (snd R F)) id' (trail.prod after)
  apply runner.of_enc_eq
  intro p
  cases h : p.2.findUnit? <;> simp [trailStep,h]

private def live (root : Rows) (i : Nat) (p : Clause' × Rows) : Prop :=
  (F p.2).length ≤ (F root).length ∧ (R p.1).length ≤ i * (2 * (F root).length + 1)

private theorem live_step (root : Rows) (i : Nat) (p : Clause' × Rows) (prev : live root i p) :
    live root (i + 1) (trailStep p) := by
  cases h : p.2.findUnit? with
  | none =>
    rw [trailStep,h]
    exact ⟨prev.1,prev.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ i))⟩
  | some l =>
    have one : [l] ∈ p.2 := CNF.mem_of_findUnit?_eq_some h
    have bits : (L l).length ≤ (F root).length :=
      ((SizedListEncoding.length_elem_le (encA := L) (encL := R) [l] l List.mem_cons_self).trans
        (SizedListEncoding.length_elem_le (encA := R) (encL := encList R) p.2 [l] one)).trans prev.1
    have rest := (CanonicalResidual.Probe.restrict_size p.2 l.1 l.2).trans prev.1
    rw [trailStep,h]
    refine ⟨rest,?_⟩
    have litSize : (BatchBinary.encLit l).length ≤ (F root).length := bits
    have lim : (encList BatchBinary.encLit p.1).length ≤ i * (2 * (F root).length + 1) := prev.2
    change (encList BatchBinary.encLit (l :: p.1)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,Nat.add_mul,Nat.one_mul]
    omega

private def unitBitBound (f : Rows) := 2 * ((F f).length * (2 * (F f).length + 1)) + 1 + (F f).length

private theorem unit_bound_poly : PolyBounded (fun f : Rows => (F f).length) unitBitBound := by
  apply PolyBounded.of_forall_le 9 2
  intro f
  unfold unitBitBound
  nlinarith

theorem unit_run_poly : ComputableInPolyTime unitRun F U := by
  refine (iterate_spec (length_list R) ((const (encOut := R) []).prod id') trail_step_poly
    live (fun _ => ⟨le_rfl,by simp [R]⟩) (fun f i p _ => live_step f i p) unit_bound_poly ?_).1
  intro f i p hi h
  have count : f.length ≤ (F f).length := SizedListEncoding.length_le (encA := R) (encL := encList R) f
  have bits := h.2.trans (Nat.mul_le_mul_right _ (hi.trans count))
  have body : (encList R p.2).length ≤ (F f).length := h.1
  simp only [length_encPair,unitBitBound]
  omega

attribute [local irreducible] TwoSAT.assignment in
theorem read_model_poly : ComputableInPolyTime (fun p : (Clause' × Rows) × Nat => readModel p.1 p.2)
    (encPair U N) B := by
  let trail := (fst U N).fst'
  let v := snd U N
  let has (b : Bool) := contains trail (v.prod (const b))
  let rest := TwoSAT.computableInPolyTime_assignment.comp ((fst U N).snd'.prod v)
  exact (has true).ite (const true) ((has false).ite (const false) rest)

attribute [local irreducible] unitRun readModel TwoSAT.solve in
theorem recover_poly : ComputableInPolyTime (fun p : Rows × List Nat => recover p.1 p.2)
    (encPair F S) (encOption S) := by
  let state := encPair U S
  let test : (Clause' × Rows) × List Nat → Nat → Bool := fun p v => readModel p.1 v
  let select := filterWithInput (test := test) (snd U S)
    (read_model_poly.comp ((fst state N).fst'.prod (snd state N)))
  let okay := TwoSAT.computableInPolyTime_solve.comp (fst U S).snd'
  let finish := okay.ite ((optionSome S).comp select) (const none)
  exact finish.comp ((unit_run_poly.comp (fst F S)).prod (snd F S))

#print axioms unit_run_poly
#print axioms read_model_poly
#print axioms recover_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice
