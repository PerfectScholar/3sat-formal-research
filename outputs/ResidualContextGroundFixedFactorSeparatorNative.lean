import ResidualContextGroundFixedFactorSeparator
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactorNative
import ResidualBinaryTorsoArticulationNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin BinaryTorsoPath

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev Q := encPair M N
private abbrev V := encPair N P
private abbrev O := encOption B
private abbrev Cut := encPair C N
private abbrev Side := encPair N (encPair P B)
private abbrev Specialize := encPair N (encPair B M)

set_option maxHeartbeats 1000000
attribute [local irreducible] Factor.ground Factor.pieces Factor.collect Split.combine

theorem graph_poly : ComputableInPolyTime graph Q Cut :=
  (Factor.incidence_graph_poly.comp (fst M N)).prod (snd M N)

theorem scopes_poly : ComputableInPolyTime scopes Q Ss := Articulation.regions_poly.comp graph_poly

theorem guard_poly : ComputableInPolyTime guard Q M := by
  let names := encAffineEquation_vars_polyTime N (snd Q E)
  let matchName := beq (snd (encPair Q E) N) (fst (encPair Q E) N).fst'.snd'
  have only := allWithInput (test := fun (q : Query × AffineEquation Nat) n => n == q.1.2) names matchName
  have af := filterWithInput (test := fun (p : Query) e => e.vars.all (· == p.2)) (fst M N).fst' only
  have cnf := Articulation.guard_poly.comp ((fst M N).snd'.prod (snd M N))
  exact af.prod cnf

theorem packets_poly : ComputableInPolyTime packets Q P := by
  let input := (fst Q Ns).fst'
  let block := snd Q Ns
  have each : ComputableInPolyTime (fun p : Query × Names => Factor.part p.1.1 p.2) (encPair Q Ns) M :=
    Factor.part_poly.comp (input.prod block)
  exact cons' guard_poly (mapWithInput (f := fun (q : Query) s => Factor.part q.1 s) scopes_poly each)

theorem refine_part_poly :
    ComputableInPolyTime (fun p : Nat × Bool × Mixed => refinePart p.1 p.2.1 p.2.2) Specialize P := by
  let tag := (fst N (encPair B M)).prod (snd N (encPair B M)).fst'
  let data := (snd N (encPair B M)).snd'
  let args := data.prod (cons' tag (const (encOut := R) []))
  have conditioned := ContextGround.rewrite_poly.comp args
  exact (Factor.pieces_poly.comp Factor.ground_poly).comp conditioned

theorem side_pieces_poly :
    ComputableInPolyTime (fun p : Nat × List Mixed × Bool => sidePieces p.1 p.2.1 p.2.2) Side P := by
  let input := fst Side M
  let item := snd Side M
  let call := input.fst'.prod (input.snd'.snd'.prod item)
  exact flatMapWithInput (f := fun (p : Nat × List Mixed × Bool) s => refinePart p.1 p.2.2 s)
    (snd N (encPair P B)).fst' (refine_part_poly.comp call)

theorem side_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Nat × List Mixed × Bool => side rank cap held width p.1 p.2.1 p.2.2)
      Side O :=
  (Factor.collect_poly rank cap held width).comp side_pieces_poly

private theorem combine_poly : ComputableInPolyTime Split.combine (encPair O O) O := by
  let yesL := beq (fst O O) (const (encOut := O) (some true))
  let yesR := beq (snd O O) (const (encOut := O) (some true))
  let noL := beq (fst O O) (const (encOut := O) (some false))
  let noR := beq (snd O O) (const (encOut := O) (some false))
  unfold Split.combine
  exact (bool_or' yesL yesR).ite (const (some true))
    ((bool_and' noL noR).ite (const (some false)) (const none))

theorem finish_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Nat × List Mixed => finish rank cap held width p.1 p.2) V O := by
  let run := side_poly rank cap held width
  let low := run.comp ((fst N P).prod ((snd N P).prod (const (encOut := B) false)))
  let src := fst V O
  let saved := snd V O
  let high := run.comp (src.fst'.prod (src.snd'.prod (const (encOut := B) true)))
  let either := combine_poly.comp (saved.prod high)
  let decide := (beq saved (const (encOut := O) (some true))).ite (const (some true)) either
  have kept : ComputableInPolyTime (fun p : Nat × List Mixed => (p,side rank cap held width p.1 p.2 false))
      V (encPair V O) := (id' (encIn := V)).prod low
  exact (decide.comp kept).of_enc_eq (fun _ => rfl)

theorem try_at_poly (rank cap held width : Nat) :
    ComputableInPolyTime (tryAt rank cap held width) Q O :=
  (finish_poly rank cap held width).comp ((snd M N).prod packets_poly)

theorem scan_poly (rank cap held width : Nat) :
    ComputableInPolyTime (scan rank cap held width) M O :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    Split.candidates_poly (try_at_poly rank cap held width)

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O := by
  let early := (Factor.collect_poly rank cap held width).comp Factor.pieces_poly
  exact (Mixed.orElse_poly early (scan_poly rank cap held width)).comp Factor.ground_poly

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  Mixed.orElse_poly (attempt_poly rank cap held width) (Split.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator
