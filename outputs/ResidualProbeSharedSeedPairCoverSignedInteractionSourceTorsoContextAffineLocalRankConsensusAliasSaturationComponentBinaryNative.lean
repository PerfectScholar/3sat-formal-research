import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationComponentBinary
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin

private abbrev E := encAffineEquation encNat
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev N := encList encNat
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev O := encOption encBool

set_option maxHeartbeats 550000
attribute [local irreducible] AffineWidthTwo.replace LocalRank.project packets

theorem constants_poly : ComputableInPolyTime constants G G := by
  have onlyEmpty : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars.isEmpty) E encBool := by
    refine (unary_le' ((length_list encNat).comp (encAffineEquation_vars_polyTime encNat id'))
      (const (encOut := encUnary) 0)).of_enc_eq ?_
    intro e
    apply congrArg encBool
    cases shape : e.vars <;> simp [shape]
  exact filter onlyEmpty

theorem component_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Names => component p.1 p.2) (encPair G N) G := by
  have input : ComputableInPolyTime (fun p : XORSAT.System × Names => ((p.1,([] : CNF Nat)),p.2))
      (encPair G N) (encPair M N) :=
    (((fst G N).prod (const ([] : CNF Nat))).prod (snd G N))
  exact ((piece_poly.comp input).fst')

theorem translate_poly : ComputableInPolyTime translate G M := by
  have fallback : ComputableInPolyTime (fun f : XORSAT.System => (f,([] : CNF Nat))) G M :=
    id'.prod (const [])
  have ready : ComputableInPolyTime
      (fun p : XORSAT.System × XORSAT.System => (([] : XORSAT.System),AffineWidthTwo.asCNF p.2))
      (encPair G G) M :=
    (const []).prod (Cofactor.AffineHorn.asCNF_poly.comp (snd G G))
  refine (optionElimWithInput
    (body := fun (_ : XORSAT.System) g => (([] : XORSAT.System),AffineWidthTwo.asCNF g))
    AffineWidthTwo.replace_poly fallback ready).of_enc_eq ?_
  intro f
  unfold translate
  cases AffineWidthTwo.replace f <;> rfl

theorem packets_poly : ComputableInPolyTime packets G P := by
  unfold packets
  exact mapWithInput sites_poly (translate_poly.comp component_poly)

theorem compress_poly : ComputableInPolyTime compress M M := by
  have eraseNames : ComputableInPolyTime (fun s : Mixed => AffineAbsorption.hidden (s,[])) M N :=
    AffineAbsorption.hidden_poly.comp (id'.prod (const []))
  have projection : ComputableInPolyTime (fun s : Mixed => LocalRank.project s []) M M := by
    unfold LocalRank.project AffineAbsorption.project
    exact (AffineRows.project_poly.comp ((fst G C).prod eraseNames)).prod (snd G C)
  have board := fst G C
  have affine : ComputableInPolyTime (fun ps : List Mixed => ps.flatMap Prod.fst) P G :=
    flatMapWithInput id' (snd P M).fst'
  have clauses : ComputableInPolyTime (fun ps : List Mixed => ps.flatMap Prod.snd) P C :=
    flatMapWithInput id' (snd P M).snd'
  have packed : ComputableInPolyTime (fun p : Mixed => (p,packets p.1)) M (encPair M P) :=
    id'.prod (packets_poly.comp board)
  let projected := fst M P
  let saved := snd M P
  have assembly : ComputableInPolyTime (fun x : Mixed × List Mixed =>
      (constants x.1.1 ++ x.2.flatMap Prod.fst,x.1.2 ++ x.2.flatMap Prod.snd)) (encPair M P) M :=
    (listAppend' (constants_poly.comp projected.fst') (affine.comp saved)).prod
    (listAppend' projected.snd' (clauses.comp saved))
  unfold compress
  exact (assembly.comp packed).comp projection

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O :=
  (Saturation.attempt_poly rank cap held width).comp compress_poly

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_decoded_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveDecoded rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly AffineBinaryAbsorption.solveBinary_poly
    (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_mixed_poly rank cap held width)
      (Saturation.attempt_poly rank cap held width))

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((solve_decoded_poly rank cap held width).comp Raw.decode_poly)
    (Saturation.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary
