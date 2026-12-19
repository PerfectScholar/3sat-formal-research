import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactor
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplitNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGroundNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev O := encOption B

set_option maxHeartbeats 950000
attribute [local irreducible] Split.onPrepared Split.narrowAnswer ContextGround.rewrite

theorem learned_poly : ComputableInPolyTime learned M R := by
  have short : ComputableInPolyTime AffineBinaryAbsorption.binary R B :=
    unary_le' (length_list L) (const (encOut := encUnary) 2)
  exact UnitGround.learn_poly.comp ((filter short).comp (snd G C))

theorem ground_poly : ComputableInPolyTime ground M M :=
  ContextGround.rewrite_poly.comp ((id' (encIn := M)).prod learned_poly)

theorem incidence_graph_poly : ComputableInPolyTime incidenceGraph M C :=
  listAppend' (LocalRank.incidence_poly.comp (fst G C)) (snd G C)

theorem scopes_poly : ComputableInPolyTime scopes M Ss :=
  regions_poly.comp incidence_graph_poly

theorem part_poly :
    ComputableInPolyTime (fun p : Mixed × Names => part p.1 p.2) (encPair M Ns) M := by
  let input := fst M Ns
  let name := snd M Ns
  exact (ComponentBinary.component_poly.comp (input.fst'.prod name)).prod
    (TwoTerminal.localRows_poly.comp (input.snd'.prod name))

theorem constants_poly : ComputableInPolyTime constants M M :=
  (ComponentBinary.constants_poly.comp (fst G C)).prod ((filter (listIsEmpty' L)).comp (snd G C))

theorem pieces_poly : ComputableInPolyTime pieces M P :=
  cons' constants_poly (mapWithInput (f := part) scopes_poly part_poly)

theorem ask_poly (rank cap held width : Nat) : ComputableInPolyTime (ask rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly Split.narrow_answer_poly
    (Split.on_prepared_poly rank cap held width)

private theorem meet_poly : ComputableInPolyTime meet (encPair O O) O := by
  let badL := beq (fst O O) (const (encOut := O) (some false))
  let badR := beq (snd O O) (const (encOut := O) (some false))
  let yesL := beq (fst O O) (const (encOut := O) (some true))
  let yesR := beq (snd O O) (const (encOut := O) (some true))
  exact (bool_or' badL badR).ite (const (some false))
    ((bool_and' yesL yesR).ite (const (some true)) (const none))

theorem step_poly (rank cap held width : Nat) :
    ComputableInPolyTime (step rank cap held width) (encPair O M) O := by
  let old := fst O M
  let trial := (ask_poly rank cap held width).comp (snd O M)
  let stop := beq old (const (encOut := O) (some false))
  exact stop.ite (const (some false)) (meet_poly.comp (old.prod trial))

theorem collect_poly (rank cap held width : Nat) :
    ComputableInPolyTime (collect rank cap held width) P O := by
  unfold collect
  apply foldl_of_bounded_growth (id' (encIn := P)) (const (encOut := O) (some true))
    (step_poly rank cap held width) (growth := 10)
  intro old q
  have bound : (O (step rank cap held width (old,q))).length ≤ 10 := by
    cases step rank cap held width (old,q) with
    | none => decide
    | some b => cases b <;> decide
  exact bound.trans (Nat.le_add_left ..)

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O :=
  (collect_poly rank cap held width).comp (pieces_poly.comp ground_poly)

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly rank cap held width)
    (Split.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor
