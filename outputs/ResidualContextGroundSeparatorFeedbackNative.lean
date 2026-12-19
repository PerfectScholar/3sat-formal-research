import ResidualContextGroundSeparatorFeedback
import ResidualContextGroundFixedFactorSeparatorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev O := encOption B
private abbrev R := encPair O O
private abbrev Q := encPair M N
private abbrev V := encPair N M
private abbrev T := encPair N (encPair P B)

set_option maxHeartbeats 950000
attribute [local irreducible] sidePieces side Separator.attemptMixed

theorem report_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Nat × Mixed => report rank cap held width p.1 p.2) V R := by
  let xs := cons' (snd N M) (const (encOut := P) [])
  let solve := side_poly rank cap held width
  have bit (b : Bool) :
      ComputableInPolyTime (fun x : Nat × Mixed => side rank cap held width x.1 [x.2] b) V O :=
    solve.comp ((fst N M).prod (xs.prod (const (encOut := B) b)))
  exact (bit false).prod (bit true)

theorem forbid_poly : ComputableInPolyTime (fun p : Nat × Profile => forbid p.1 p.2) (encPair N R) C := by
  let source := fst N R
  let reply := snd N R
  let yes := beq reply.fst' (const (encOut := O) (some false))
  let no := beq reply.snd' (const (encOut := O) (some false))
  let units (b : Bool) := cons' (cons' (source.prod (const (encOut := B) b))
    (const (encOut := BatchBinary.encRow) [])) (const (encOut := C) [])
  exact listAppend' (yes.ite (units true) (const (encOut := C) []))
    (no.ite (units false) (const (encOut := C) []))

theorem replace_poly :
    ComputableInPolyTime (fun p : Nat × Mixed × Profile => replace p.1 p.2.1 p.2.2)
      (encPair N (encPair M R)) M := by
  let src := fst N (encPair M R)
  let data := snd N (encPair M R)
  let paper := data.fst'
  let reps := data.snd'
  let decided := bool_and' (optionIsSome reps.fst') (optionIsSome reps.snd')
  let bans := forbid_poly.comp (src.prod reps)
  let finish := (const (encOut := G) []).prod bans
  let keep := paper.fst'.prod (listAppend' paper.snd' bans)
  exact decided.ite finish keep

theorem replacement_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Nat × Mixed => replacement rank cap held width p.1 p.2) V M :=
  (replace_poly.comp ((fst N M).prod ((snd N M).prod (report_poly rank cap held width)))).of_enc_eq
    (fun _ => rfl)

theorem rebuild_poly : ComputableInPolyTime rebuild P M := by
  have board : ComputableInPolyTime (fun ps : List Mixed => ps.flatMap Prod.fst) P G :=
    flatMapWithInput id' (snd P M).fst'
  have cnf : ComputableInPolyTime (fun ps : List Mixed => ps.flatMap Prod.snd) P C :=
    flatMapWithInput id' (snd P M).snd'
  exact board.prod cnf

theorem compress_at_poly (rank cap held width : Nat) :
    ComputableInPolyTime (compressAt rank cap held width) Q M := by
  let ctx := fst Q M
  let one := (replacement_poly rank cap held width).comp (ctx.snd'.prod (snd Q M))
  exact rebuild_poly.comp (mapWithInput (f := fun (q : Query) p => replacement rank cap held width q.2 p)
    packets_poly one)

theorem try_at_poly (rank cap held width : Nat) :
    ComputableInPolyTime (tryAt rank cap held width) Q O :=
  (Separator.attempt_mixed_poly rank cap held width).comp (compress_at_poly rank cap held width)

theorem scan_poly (rank cap held width : Nat) :
    ComputableInPolyTime (scan rank cap held width) M O :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    Split.candidates_poly (try_at_poly rank cap held width)

theorem solve_decoded_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveDecoded rank cap held width) M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Separator.attempt_mixed_poly rank cap held width)
    (scan_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((solve_decoded_poly rank cap held width).comp Raw.decode_poly)
    (Split.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback
