import ResidualIncidencePhaseIdentificationContextualEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligible_pair_poly shared_rows_poly pairs_poly eligiblePair pairs)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 19500
set_option maxHeartbeats 2050000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOracle
private abbrev K := encPair N N
private abbrev I := encPair F K
private abbrev D := encPair F F
private abbrev Cells := encPair D D
private abbrev Data := encPair F (encPair F Cells)
private abbrev Guard := encPair O R
private abbrev Query := encPair (encPair O F) R
private abbrev Cache := encPair O (encPair F (encPair F F))
private abbrev Task := encPair F (encPair F (encPair F F))
private abbrev Out := encOption F
private abbrev Verdict := encOption B

private theorem denial_poly :
    ComputableInPolyTime (fun z : Clause' × Clause' => denialPins z.1 z.2) (encPair R R) R := by
  have neg : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact (map neg).comp (listAppend' (fst R R) (snd R R))

attribute [local irreducible] ProjectedPins.Shared.check in
private theorem excludes_poly :
    ComputableInPolyTime (fun z : (Oracle × Clause') × Clause' => excludes z.1.1 z.1.2 z.2)
      (encPair Guard R) B := by
  let q := fst (encPair Guard R) L
  let old := q.fst'
  let pins := cons' (snd (encPair Guard R) L) old.snd'
  let deny := bool_not.comp (pins_poly.comp (old.fst'.prod pins))
  exact allWithInput (test := fun (z : (Oracle × Clause') × Clause') l =>
    !ProjectedPins.Shared.check z.1.1 (l :: z.1.2)) (snd Guard R) deny

attribute [local irreducible] excludes ProjectedPins.Shared.check in
private theorem blocked_poly :
    ComputableInPolyTime (fun z : (Oracle × Rows) × Clause' => blocked z.1.1 z.1.2 z.2)
      Query B := by
  let env := fst (encPair O F) R
  let pins := snd (encPair O F) R
  let direct := bool_not.comp (pins_poly.comp (env.fst'.prod pins))
  let cache := fst Query R
  let packet := cache.fst'.fst'.prod cache.snd'
  let inspect := excludes_poly.comp (packet.prod (snd Query R))
  let found := anyWithInput (test := fun (z : (Oracle × Rows) × Clause') row =>
    excludes z.1.1 z.2 row) env.snd' inspect
  exact bool_or' direct found

attribute [local irreducible] blocked denialPins in
theorem covers_poly :
    ComputableInPolyTime (fun z : Rows × (Rows × (Rows × Rows)) => covers z.1 z.2.1 z.2.2.1 z.2.2.2)
      Task B := by
  let entry := encPair Cache R
  let initial := fst entry R
  let base := initial.fst'
  let oracle := base.fst'.prod base.snd'.fst'
  let pins := denial_poly.comp (initial.snd'.prod (snd entry R))
  let probe := blocked_poly.comp (oracle.prod pins)
  let inner := allWithInput (test := fun (z : (Oracle × (Rows × (Rows × Rows))) × Clause') s =>
    blocked z.1.1 z.1.2.1 (denialPins z.2 s)) (fst Cache R).snd'.snd'.snd' probe
  let outer := allWithInput (test := fun (z : Oracle × (Rows × (Rows × Rows))) r =>
    z.2.2.2.all fun s => blocked z.1 z.2.1 (denialPins r s)) (snd O (encPair F D)).snd'.fst' inner
  let cached := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp (fst F (encPair F D))
  exact outer.comp (cached.prod (snd F (encPair F D)))

attribute [local irreducible] covers in
private theorem accepts_false_poly :
    ComputableInPolyTime (fun d : Rows × Sheet => accepts d.1 d.2 false) Data B := by
  let outer := fst F (encPair F Cells)
  let frame := (snd F (encPair F Cells)).fst'
  let cell := (snd F (encPair F Cells)).snd'
  let kept := cell.fst'.fst'.prod cell.snd'.snd'
  let args := outer.prod kept
  let l := listAppend' frame cell.fst'.snd'
  let r := listAppend' frame cell.snd'.fst'
  exact bool_and' (covers_poly.comp (l.prod args)) (covers_poly.comp (r.prod args))

attribute [local irreducible] covers in
private theorem accepts_true_poly :
    ComputableInPolyTime (fun d : Rows × Sheet => accepts d.1 d.2 true) Data B := by
  let outer := fst F (encPair F Cells)
  let frame := (snd F (encPair F Cells)).fst'
  let cell := (snd F (encPair F Cells)).snd'
  let kept := cell.fst'.snd'.prod cell.snd'.fst'
  let args := outer.prod kept
  let l := listAppend' frame cell.fst'.fst'
  let r := listAppend' frame cell.snd'.snd'
  exact bool_and' (covers_poly.comp (l.prod args)) (covers_poly.comp (r.prod args))

attribute [local irreducible] accepts in
private theorem choose_poly : ComputableInPolyTime choose Data (encOption B) :=
  accepts_false_poly.ite (const (some false)) (accepts_true_poly.ite (const (some true)) (const none))

private theorem context_poly :
    ComputableInPolyTime (fun z : Rows × (Nat × Nat) => context z.1 z.2.1 z.2.2) I Data :=
  shared_rows_poly.prod prepare_poly

attribute [local irreducible] choose context identify eligiblePair in
theorem offer_poly : ComputableInPolyTime (fun z : Rows × (Nat × Nat) => offer z.1 z.2.1 z.2.2) I Out := by
  let make := optionMapWithInput
    (f := fun (z : Rows × (Nat × Nat)) flip => identify z.1 z.2.1 z.2.2 flip)
    (choose_poly.comp context_poly) identify_poly
  exact eligible_pair_poly.ite make (const none)

attribute [local irreducible] offer pairs in
theorem next_poly : ComputableInPolyTime next F Out := findSome_poly pairs_poly offer_poly

attribute [local irreducible] next PhaseIdentification.solve in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let old := PhaseIdentification.solve_poly
  let tail := optionElimWithInput (body := fun (_ : Rows) g => PhaseIdentification.solve g)
    next_poly (const none) (old.comp (snd F F))
  let result := optionElimWithInput (body := fun (_ : Rows) v => some v)
    old tail ((optionSome B).comp (snd F B))
  exact result.of_enc_eq (fun f => by
    unfold solve
    cases PhaseIdentification.solve f
    · cases next f <;> rfl
    · rfl)

#print axioms covers_poly
#print axioms offer_poly
#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual
