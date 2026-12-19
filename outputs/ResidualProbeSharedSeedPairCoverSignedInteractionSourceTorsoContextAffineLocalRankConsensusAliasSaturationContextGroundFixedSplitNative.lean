import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedSplit
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encPair M N
private abbrev P := encPair M L

set_option maxHeartbeats 1000000
attribute [local irreducible] Fixed.close Fixed.prepare Saturation.attempt ContextGround.rewrite

theorem conditioned_poly :
    ComputableInPolyTime (fun p : Mixed × Lit => conditioned p.1 p.2) P M :=
  Fixed.close_poly.comp (ContextGround.rewrite_poly.comp
    ((fst M L).prod (cons' (snd M L) (const (encOut := R) []))))

theorem narrow_answer_poly : ComputableInPolyTime narrowAnswer M O := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  have row : ComputableInPolyTime narrowRow E B :=
    unary_le' ((length_list N).comp vars) (const (encOut := encUnary) 2)
  have ordinary : ComputableInPolyTime AffineBinaryAbsorption.binary R B :=
    unary_le' (length_list L) (const (encOut := encUnary) 2)
  have fitA := allWithInput (test := fun (_ : Mixed) e => narrowRow e) (fst G C) (row.comp (snd M E))
  have fitB := allWithInput (test := fun (_ : Mixed) r => AffineBinaryAbsorption.binary r)
    (snd G C) (ordinary.comp (snd M R))
  let compiled := listAppend' (snd G C) (Cofactor.AffineHorn.asCNF_poly.comp (fst G C))
  let answer := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp compiled)
  exact (bool_and' fitA fitB).ite answer (const none)

theorem on_branch_poly (rank cap held width : Nat) :
    ComputableInPolyTime (onBranch rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly narrow_answer_poly (Saturation.attempt_poly rank cap held width)

theorem branch_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Mixed × Lit => branch rank cap held width p.1 p.2) P O :=
  (on_branch_poly rank cap held width).comp conditioned_poly

private theorem combine_poly : ComputableInPolyTime combine (encPair O O) O := by
  let yesL := beq (fst O O) (const (encOut := O) (some true))
  let yesR := beq (snd O O) (const (encOut := O) (some true))
  let noL := beq (fst O O) (const (encOut := O) (some false))
  let noR := beq (snd O O) (const (encOut := O) (some false))
  exact (bool_or' yesL yesR).ite (const (some true))
    ((bool_and' noL noR).ite (const (some false)) (const none))

theorem try_at_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Mixed × Nat => tryAt rank cap held width p.1 p.2) V O := by
  let ask := branch_poly rank cap held width
  let left := ask.comp ((fst M N).prod ((snd M N).prod (const (encOut := B) false)))
  let src := fst V O
  let saved := snd V O
  let right := ask.comp (src.fst'.prod (src.snd'.prod (const (encOut := B) true)))
  let finished := combine_poly.comp (saved.prod right)
  let after := (beq saved (const (encOut := O) (some true))).ite (const (some true)) finished
  have shared : ComputableInPolyTime (fun p : Mixed × Nat => (p,branch rank cap held width p.1 (p.2,false)))
      V (encPair V O) := (id' (encIn := V)).prod left
  exact (after.comp shared).of_enc_eq (fun _ => rfl)

theorem candidates_poly : ComputableInPolyTime candidates M Ns :=
  (AutarkyProfile.dedup_poly N).comp
    (listAppend' ((CNF.computableInPolyTime_vars N).comp (snd G C)) (AffineRows.labels_poly.comp (fst G C)))

theorem scan_poly (rank cap held width : Nat) :
    ComputableInPolyTime (scan rank cap held width) M O :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    candidates_poly (try_at_poly rank cap held width)

theorem on_prepared_poly (rank cap held width : Nat) :
    ComputableInPolyTime (onPrepared rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Saturation.attempt_poly rank cap held width)
    (scan_poly rank cap held width)

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  ((on_prepared_poly rank cap held width).comp Fixed.prepare_poly).comp Raw.decode_poly

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly rank cap held width)
    (ContextGround.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split
