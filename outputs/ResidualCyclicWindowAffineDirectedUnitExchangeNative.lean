import ResidualCyclicWindowAffineDirectedUnitExchangeCompile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open SharedAffineDenialReplay (encBook encCut)

set_option maxRecDepth 17800
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encPair (encPair O encBook) R
private abbrev J := encPair C R
private abbrev W := encPair B R
private abbrev Out := encOption B
private abbrev Inputs := encPair S L

attribute [local irreducible] GuardImplicationTable.build SharedAffineDenialReplay.build in
theorem prepare_poly : ComputableInPolyTime prepare S C := by
  let f := snd G F
  let table := GuardImplicationTable.build_poly.comp f
  let affine := SharedAffineDenialReplay.build_poly.comp CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.core_poly
  exact (table.prod affine).prod (GuardImplicationTable.vertices_poly.comp f)

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

private theorem forbid_poly : ComputableInPolyTime
    (fun q : Clause Nat × Literal Nat => forbid q.1 q.2) (encPair R L) R :=
  cons' (negate_poly.comp (snd R L)) (fst R L)

attribute [local irreducible] forbid GuardedPrivateEnvelope.possible SharedAffineDenialReplay.survives in
private theorem excludes_poly : ComputableInPolyTime
    (fun q : ((Cache × SharedAffineDenialReplay.Cut) × Clause Nat) × Literal Nat => excludes q.1 q.2)
    (encPair (encPair (encPair C encCut) R) L) B := by
  let X := encPair (encPair C encCut) R
  let p := fst X L
  let l := snd X L
  let c := p.fst'.fst'.fst'
  let r := forbid_poly.comp (p.snd'.prod l)
  let binary := GuardedPrivateEnvelope.possible_poly.comp (c.fst'.prod r)
  let one := cons' (negate_poly.comp l) (const (encOut := R) [])
  let affine := SharedAffineDenialReplay.survives_poly.comp (c.snd'.prod (p.fst'.snd'.prod one))
  exact bool_or' (bool_not.comp binary) (bool_not.comp affine)

attribute [local irreducible] excludes SharedAffineDenialReplay.condition in
theorem step_poly : ComputableInPolyTime (fun q : Job × Clause Nat => step q.1 q.2) (encPair J R) R := by
  let job := fst J R
  let c := job.fst'
  let known := snd J R
  let pins := listAppend' job.snd' known
  let book := c.fst'.snd'
  let branch := SharedAffineDenialReplay.condition_poly.comp (book.prod pins)
  let X := encPair (encPair C encCut) R
  let Q := encPair X (encPair R R)
  let args := ((c.prod branch).prod pins).prod (known.prod c.snd')
  let f := fst Q L
  let l := snd Q L
  let existing := contains f.snd'.fst' l
  let test := excludes_poly.comp (f.fst'.prod l)
  let keep := filterWithInput
    (test := fun (p : ((Cache × SharedAffineDenialReplay.Cut) × Clause Nat) × (Clause Nat × Clause Nat)) l =>
      p.2.1.contains l || excludes p.1 l)
    (snd X (encPair R R)).snd' (bool_or' existing test)
  exact keep.comp args

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime (fun q : Job × Snapshot => tick q.1 q.2) (encPair J W) W := by
  let old := snd J W
  let next := step_poly.comp ((fst J W).prod old.snd')
  let n := (length_list L).comp (fst R R)
  let m := (length_list L).comp (snd R R)
  let mark := (beq n m).prod (fst R R)
  exact old.fst'.ite old (mark.comp (next.prod old.snd'))

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close J R := by
  let bank := (fst C R).snd'
  let count := (length_list L).comp bank
  have memory : ComputableInPolyTime (fun p : Job => (false,p.1.2)) J W :=
    (const false).prod bank
  have bound (p : Job) (i : Nat) (_ : i ≤ p.1.2.length) :
      (W ((tick p)^[i] (false,[]))).length ≤ (W (false,p.1.2)).length := by
    have keep := (replay_inv p i).1
    rw [length_encPair,length_encPair]
    cases (replay p i).1 <;> exact Nat.add_le_add_left (length_encList_sublist L keep) _
  exact (snd B R).comp
    (iterateWith (par := id) (step := tick) id' count (const (false,[])) tick_poly memory.polyBounded_length bound)

attribute [local irreducible] GuardedPrivateEnvelope.possible SharedAffineDenialReplay.survives SharedAffineDenialReplay.condition in
theorem consistent_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => consistent p.1 p.2) J B := by
  let c := (fst C R).fst'
  let r := snd C R
  let binary := GuardedPrivateEnvelope.possible_poly.comp (c.fst'.prod r)
  let book := c.snd'
  let branch := SharedAffineDenialReplay.condition_poly.comp (book.prod r)
  let affine := SharedAffineDenialReplay.survives_poly.comp (book.prod (branch.prod (const (encOut := R) [])))
  exact bool_and' binary affine

attribute [local irreducible] consistent close in
theorem search_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => search p.1 p.2) J B :=
  bool_not.comp (consistent_poly.comp ((fst C R).prod (listAppend' (snd C R) close_poly)))

attribute [local irreducible] Fixed.frame in
private theorem base_poly : ComputableInPolyTime (fun p : State × Literal Nat => base p.1 p.2) Inputs S :=
  (fst S L).fst'.prod Fixed.frame_poly

attribute [local irreducible] prepare search in
theorem learn_from_poly : ComputableInPolyTime (fun p : State × CNF Nat => learnFrom p.1 p.2) (encPair S F) F := by
  let f := snd (encPair C F) R
  let c := (fst (encPair C F) R).fst'
  let scan := filterWithInput (test := fun (p : Cache × CNF Nat) r => search p.1 r)
    (snd C F) (search_poly.comp (c.prod f))
  exact scan.comp ((prepare_poly.comp (fst S F)).prod (snd S F))

attribute [local irreducible] base learnFrom ThreatClosure.threats in
theorem frame_poly : ComputableInPolyTime (fun p : State × Literal Nat => frame p.1 p.2) Inputs F :=
  (listAppend' (fst S F).snd' learn_from_poly).comp (base_poly.prod ThreatClosure.threats_poly)

attribute [local irreducible] frame compileAgainst in
theorem compile_poly : ComputableInPolyTime (fun p : State × Literal Nat => compile p.1 p.2) Inputs S :=
  ThreatClosure.compile_against_poly.comp (id'.prod frame_poly)

attribute [local irreducible] compile ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun p : State × Literal Nat => mask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_poly) (const none)

#print axioms prepare_poly
#print axioms search_poly
#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange
