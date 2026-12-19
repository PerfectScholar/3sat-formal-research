import ResidualSameScopeClosedHornDecision

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev T := encPair V WS
private abbrev TS := encList T
private abbrev Q := encOracle
private abbrev O := encOption B
private abbrev S := encPair B TS

private theorem scope_pins_poly :
    ComputableInPolyTime (fun p : Table × List Bool => pins p.1 p.2) (encPair T W) R := by
  let I := encPair T W
  let q := fst I N
  let v := snd I N
  let lookup := value_poly.comp ((q.fst'.fst'.prod q.snd').prod v)
  exact mapWithInput (f := fun (p : Table × List Bool) v => (v,value p.1.1 p.2 v))
    (fst T W).fst' (v.prod lookup)

private theorem ask_poly :
    ComputableInPolyTime (fun p : (Oracle × Table) × List Bool => ask p.1.1 p.1.2 p.2)
      (encPair (encPair Q T) W) B := by
  let q := fst (encPair Q T) W
  let w := snd (encPair Q T) W
  let chosen := scope_pins_poly.comp (q.snd'.prod w)
  exact PinSummary.ExteriorScope.GuardedPrivateEnvelope.pins_poly.comp (q.fst'.prod chosen)

private theorem prune_poly :
    ComputableInPolyTime (fun p : Oracle × Table => prune p.1 p.2) (encPair Q T) T := by
  let old := snd Q T
  let fresh := filterWithInput (test := fun (p : Oracle × Table) w => ask p.1 p.2 w) old.snd' ask_poly
  exact old.fst'.prod fresh

attribute [local irreducible] prune scaffold in
theorem shared_step_poly : ComputableInPolyTime sharedStep TS TS := by
  let ctx := encPair Q TS
  let per := prune_poly.comp ((fst ctx T).fst'.prod (snd ctx T))
  let all := mapWithInput (f := fun (p : Oracle × Tables) t => prune p.1 t) (snd Q TS) per
  exact all.comp ((build_poly.comp scaffold_poly).prod id')

private theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  obtain ⟨done,ts⟩ := s
  cases done
  · have next : (TS (sharedStep ts)).length ≤ (TS ts).length := by
      rw [shared_step_exact]
      simpa only [Function.iterate_one] using close_round_bits ts 1
    simp only [tick,S,length_encPair,encBool_apply,List.length_singleton,Bool.false_eq_true,ite_false]
    omega
  · exact le_rfl

attribute [local irreducible] sharedStep in
private theorem tick_poly : ComputableInPolyTime tick S S := by
  let ts := snd B TS
  let ready := ts.prod (shared_step_poly.comp ts)
  let next := snd TS TS
  let stage := (beq next (fst TS TS)).prod next
  exact (fst B TS).ite id' (stage.comp ready)

theorem shared_close_poly : ComputableInPolyTime sharedClose TS TS := by
  have fuel : ComputableInPolyTime tally TS encUnary :=
    (length_list W).comp (flatMapWithInput (f := fun (_ : Tables) t => t.2) id' (snd TS T).snd')
  have loop := iterate_of_bounded_growth (encIn := TS) (encState := S)
    fuel ((const false (encOut := B)).prod (id' (encIn := TS)))
    tick_poly (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact loop.snd'

private theorem blocker_poly :
    ComputableInPolyTime (fun p : Table × List Bool => blocker p.1 p.2) (encPair T W) R := by
  let I := encPair T W
  let q := fst I N
  let v := snd I N
  let lookup := value_poly.comp ((q.fst'.fst'.prod q.snd').prod v)
  exact mapWithInput (f := fun (p : Table × List Bool) v => (v,!(value p.1.1 p.2 v)))
    (fst T W).fst' (v.prod (bool_not.comp lookup))

private theorem blockers_poly : ComputableInPolyTime blockers T C := by
  let rejected := filterWithInput (test := fun (t : Table) w => !wordFits t w)
    (const (encOut := WS) words) (bool_not.comp wordFits_poly)
  exact mapWithInput (f := fun (t : Table) w => blocker t w) rejected blocker_poly

private theorem lower_poly :
    ComputableInPolyTime (fun p : Table × Clause Nat => lower p.1 p.2) (encPair T R) R := by
  let seed := (AutarkyProfile.dedup_poly L).comp (snd T R)
  exact (SameScopeTrim.sweep_poly 3).comp ((fst T R).prod (seed.prod seed))

private theorem prime_rows_poly : ComputableInPolyTime primeRows T C :=
  mapWithInput (f := fun (t : Table) r => lower t r) blockers_poly lower_poly

theorem compile_poly : ComputableInPolyTime compile TS C :=
  flatMapWithInput (f := fun (_ : Tables) t => primeRows t) id' (prime_rows_poly.comp (snd TS T))

theorem ready_poly : ComputableInPolyTime ready C C :=
  compile_poly.comp (shared_close_poly.comp tables_poly)

theorem run_poly : ComputableInPolyTime run C O :=
  narrow_poly.ite (Orientation.decideHorn_poly.comp ready_poly) (const none)

theorem phase_recover_poly : ComputableInPolyTime phaseRecover C (encOption C) :=
  (beq (run_poly.comp Phase.board_poly) (const (some true))).ite
    ((optionSome C).comp PinnedBalancedPadding.strip_poly) (const none)

attribute [local irreducible] narrow phaseRecover PinnedBalancedPadding.Phases.solve in
private theorem try_phase_poly : ComputableInPolyTime tryPhase C O := by
  let recover :=
    optionElimWithInput (body := fun (_ : Rows) g => PinnedBalancedPadding.Phases.solve g)
      phase_recover_poly (const none) (Phase.solve_poly.comp (snd C C))
  exact (narrow_poly.ite recover (const none)).of_enc_eq (fun f => by
    unfold tryPhase
    cases narrow f
    · rfl
    · simp only [ite_true]
      cases phaseRecover f <;> rfl)

attribute [local irreducible] run tryPhase in
private theorem try_local_poly : ComputableInPolyTime tryLocal C O :=
  (optionElimWithInput (body := fun (_ : Rows) b => some b) run_poly try_phase_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      unfold tryLocal
      cases run f <;> rfl)

attribute [local irreducible] PinnedBalancedPadding.Phases.solve tryLocal in
theorem solve_poly : ComputableInPolyTime solve C O :=
  (optionElimWithInput (body := fun (_ : Rows) b => some b) Phase.solve_poly try_local_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      unfold solve
      cases PinnedBalancedPadding.Phases.solve f <;> rfl)

#print axioms shared_step_poly
#print axioms shared_close_poly
#print axioms compile_poly
#print axioms ready_poly
#print axioms run_poly
#print axioms phase_recover_poly
#print axioms solve_poly

end CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn
