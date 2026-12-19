import ResidualAffineCoverAliasContactProjection
import ResidualAffineCoverAliasContactClosureNative
import ResidualAffineCoverAliasContactLearningNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 8500
set_option maxHeartbeats 1000000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev TL := encPair L L
private abbrev T := encPair L TL
private abbrev V := encList T

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem oppositeTail_poly : ComputableInPolyTime oppositeTail T T := by
  let right := snd L TL
  exact (fst L TL).prod (right.fst'.prod (negate_poly.comp right.snd'))

theorem matched_poly : ComputableInPolyTime matched (encPair V T) B := by
  let member := snd V T
  have eligible := bool_not.comp member.snd'.snd'.snd'
  have hasOther := contains (fst V T) (oppositeTail_poly.comp member)
  exact bool_and' eligible hasOther

private theorem toDenial_poly : ComputableInPolyTime toDenial T R := by
  let p := negate_poly.comp (fst L TL)
  let q := negate_poly.comp (snd L TL).fst'
  exact cons' p (cons' q (const []))

theorem fromCache_poly : ComputableInPolyTime fromCache V C := by
  have pairs : ComputableInPolyTime (fun cache : List SignedTriple => cache.filter fun t => matched (cache,t)) V V :=
    filterWithInput id' matched_poly
  exact AutarkyProfile.uniqueRows_poly.comp ((map toDenial_poly).comp pairs)

theorem project_poly : ComputableInPolyTime project C C :=
  fromCache_poly.comp refuted_poly

theorem addPairs_poly : ComputableInPolyTime addPairs C C :=
  listAppend' id' project_poly

theorem reject_poly : ComputableInPolyTime reject C B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (listAppend' SourceTorso.binary_rows_poly project_poly))

theorem rejectAfterClose_poly : ComputableInPolyTime rejectAfterClose C B :=
  reject_poly.comp Closure.close_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection
