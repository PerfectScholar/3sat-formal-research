import ResidualContextGroundConditionedBinary
import ResidualSharedAffineDenialReplayNative
import ResidualContextGroundSharedPruningNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath
open SharedAffineDenialReplay (Book Cut encBook encCut)
open PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev H := encPair C C
private abbrev V := encPair encBook H
private abbrev W := encPair encBook (encPair encCut C)

set_option maxHeartbeats 1300000
attribute [local irreducible] SharedAffineDenialReplay.build SharedAffineDenialReplay.condition
  SharedAffineDenialReplay.survives ContextGround.ambient AffineBinaryAbsorption.solveBinary
  Prune.attempt Prune.solveCNF Raw.decode

theorem core_poly : ComputableInPolyTime core M G := by
  let zero := const (encIn := N) (encOut := encList N) []
  let two := cons' id' (cons' id' zero)
  have pad : ComputableInPolyTime zeroLabel N (encAffineEquation N) :=
    encAffineEquation_mk_polyTime N two (const false)
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let hull := AffineFrameConsequences.hull_poly.comp Relaxation.binary_frame_poly
  exact (listAppend' (listAppend' (fst G C) hull) ((map pad).comp names)).of_enc_eq
    (fun _ => by rw [core,ContextGround.ambient]; rfl)

theorem setup_poly : ComputableInPolyTime setup M V := by
  let book := SharedAffineDenialReplay.build_poly.comp core_poly
  let frame := Relaxation.binary_frame_poly
  let cats := GuardPrivate.catalog_poly.comp (CNF.computableInPolyTime_distinctVars N)
  exact (book.prod ((id'.prod cats).comp frame)).of_enc_eq (fun _ => rfl)

theorem summary_poly : ComputableInPolyTime (fun p : Book × Cut × CNF Nat => summary p.1 p.2.1 p.2.2) W C := by
  let tag := fst W R
  let c := snd W R
  let survives := SharedAffineDenialReplay.survives_poly.comp (tag.fst'.prod (tag.snd'.fst'.prod c))
  exact filterWithInput (test := fun (p : Book × Cut × CNF Nat) c => !SharedAffineDenialReplay.survives p.1 p.2.1 c)
    ((snd encBook (encPair encCut C)).snd') (bool_not.comp survives)

theorem query_poly : ComputableInPolyTime (fun p : Env × Clause Nat => query p.1 p.2) (encPair V R) C := by
  let p := fst V R
  let r := snd V R
  let b := p.fst'
  let cut := SharedAffineDenialReplay.condition_poly.comp (b.prod r)
  let needed := b.prod (cut.prod p.snd'.snd')
  exact listAppend' p.snd'.fst' (summary_poly.comp needed)

theorem refuted_poly : ComputableInPolyTime (fun p : Env × Clause Nat => refuted p.1 p.2) (encPair V R) B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp query_poly)

theorem prune_poly : ComputableInPolyTime prune M M := by
  let input := encPair M V
  let p := fst input R
  let r := snd input R
  let remove := bool_and' (Prune.ternary_poly.comp r) (refuted_poly.comp (p.snd'.prod r))
  have filtered := filterWithInput (test := fun (p : Mixed × Env) r => !drop p.2 r)
    ((fst M V).snd') (bool_not.comp remove)
  exact ((fst G C).prod (filtered.comp (id'.prod setup_poly))).of_enc_eq (fun _ => rfl)

theorem finish_poly (rank cap held width : Nat) : ComputableInPolyTime (finish rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly AffineBinaryAbsorption.solveBinary_poly
    (Prune.attempt_poly rank cap held width)

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O :=
  (finish_poly rank cap held width).comp prune_poly

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (Prune.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned
