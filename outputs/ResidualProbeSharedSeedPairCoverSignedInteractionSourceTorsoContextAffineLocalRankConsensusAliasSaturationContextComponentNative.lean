import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextComponent
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationComponentBinaryNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin

private abbrev C := encCNF
private abbrev E := encAffineEquation encNat
private abbrev G := XORSAT.encoding
private abbrev N := encList encNat
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev O := encOption encBool

set_option maxHeartbeats 650000
attribute [local irreducible] AffineWidthTwo.replace packets frameFacts LocalRank.project

theorem frame_facts_poly : ComputableInPolyTime frameFacts C G := by
  unfold frameFacts
  have narrow : ComputableInPolyTime AffineBinaryAbsorption.binary BatchBinary.encRow encBool :=
    unary_le' (length_list BatchBinary.encLit) (const (encOut := encUnary) 2)
  exact AffineFrameConsequences.hull_poly.comp (filter narrow)

theorem on_block_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Names => onBlock p.1 p.2) (encPair G N) G := by
  let pair := encPair G N
  let item := encPair pair E
  have inside : ComputableInPolyTime (fun p : (XORSAT.System × Names) × AffineEquation Nat =>
      p.2.vars.all p.1.2.contains) item encBool :=
    allWithInput (test := fun (p : (XORSAT.System × Names) × AffineEquation Nat) v => p.1.2.contains v)
      (encAffineEquation_vars_polyTime encNat (snd pair E))
      (contains (fst item encNat).fst'.snd' (snd item encNat))
  exact filterWithInput (fst G N) inside

theorem translate_poly : ComputableInPolyTime (fun p : XORSAT.System × XORSAT.System =>
    translate p.1 p.2) (encPair G G) M := by
  let pair := encPair G G
  have joined : ComputableInPolyTime (fun p : XORSAT.System × XORSAT.System => p.1 ++ p.2) pair G :=
    listAppend' (fst G G) (snd G G)
  have fallback : ComputableInPolyTime (fun p : XORSAT.System × XORSAT.System => (p.1,([] : CNF Nat))) pair M :=
    (fst G G).prod (const [])
  have success : ComputableInPolyTime (fun p : (XORSAT.System × XORSAT.System) × XORSAT.System =>
      (([] : XORSAT.System),AffineWidthTwo.asCNF p.2)) (encPair pair G) M :=
    (const []).prod (Cofactor.AffineHorn.asCNF_poly.comp (snd pair G))
  refine (optionElimWithInput
    (body := fun (_ : XORSAT.System × XORSAT.System) g => (([] : XORSAT.System),AffineWidthTwo.asCNF g))
    (AffineWidthTwo.replace_poly.comp joined) fallback success).of_enc_eq ?_
  intro f
  rfl

theorem packets_poly : ComputableInPolyTime (fun p : XORSAT.System × XORSAT.System => packets p.1 p.2)
    (encPair G G) P := by
  unfold packets
  let pair := encPair G G
  let input := fst pair N
  let block := snd pair N
  let source := ComponentBinary.component_poly.comp (input.fst'.prod block)
  let localFacts := on_block_poly.comp (input.snd'.prod block)
  exact mapWithInput (sites_poly.comp (fst G G)) (translate_poly.comp (source.prod localFacts))

theorem assemble_poly : ComputableInPolyTime (fun p : Mixed × XORSAT.System => assemble p.1 p.2)
    (encPair M G) M := by
  let input := fst M G
  have discover : ComputableInPolyTime (fun q : Mixed × XORSAT.System =>
      (q.1,packets q.1.1 q.2)) (encPair M G) (encPair M P) :=
    input.prod (packets_poly.comp (input.fst'.prod (snd M G)))
  have rows : ComputableInPolyTime (fun work : List Mixed => work.flatMap Prod.fst) P G :=
    flatMapWithInput id' (snd P M).fst'
  have clauses : ComputableInPolyTime (fun work : List Mixed => work.flatMap Prod.snd) P C :=
    flatMapWithInput id' (snd P M).snd'
  let before := fst M P
  let saved := snd M P
  have join : ComputableInPolyTime (fun q : Mixed × List Mixed =>
      (ComponentBinary.constants q.1.1 ++ q.2.flatMap Prod.fst,q.1.2 ++ q.2.flatMap Prod.snd)) (encPair M P) M :=
    (listAppend' (ComponentBinary.constants_poly.comp before.fst') (rows.comp saved)).prod
      (listAppend' before.snd' (clauses.comp saved))
  unfold assemble
  exact join.comp discover

theorem compress_poly : ComputableInPolyTime compress M M := by
  have erased : ComputableInPolyTime (fun s : Mixed => AffineAbsorption.hidden (s,[])) M N :=
    AffineAbsorption.hidden_poly.comp ((id' (encIn := M)).prod (const (encOut := N) []))
  have projection : ComputableInPolyTime (fun s : Mixed => LocalRank.project s []) M M := by
    unfold LocalRank.project AffineAbsorption.project
    exact (AffineRows.project_poly.comp ((fst G C).prod erased)).prod (snd G C)
  have prepared : ComputableInPolyTime (fun p : Mixed => (p,frameFacts p.2)) M (encPair M G) :=
    (id' (encIn := M)).prod (frame_facts_poly.comp (snd G C))
  have packed : ComputableInPolyTime (fun p : Mixed => assemble p (frameFacts p.2)) M M :=
    assemble_poly.comp prepared
  unfold compress
  exact packed.comp projection

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O :=
  (Saturation.attempt_poly rank cap held width).comp compress_poly

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_decoded_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveDecoded rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_mixed_poly rank cap held width)
    (ComponentBinary.solve_decoded_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((solve_decoded_poly rank cap held width).comp Raw.decode_poly)
    (Saturation.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent
