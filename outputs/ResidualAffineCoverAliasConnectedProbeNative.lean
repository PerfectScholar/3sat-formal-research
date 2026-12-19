import ResidualAffineCoverAliasConnectedProbeSchedule

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev M := encList V
private abbrev T := encPair N (encPair N N)
private abbrev ST := encPair L (encPair L L)
private abbrev SQ := encPair C ST
private abbrev BQ := encPair C T
private abbrev Options := encPair N (encPair V V)
private abbrev RW := encPair V Options
private abbrev PW := encPair M Options
private abbrev Neighbors := encPair V (encPair V V)
private abbrev CT := encPair M (encPair T Neighbors)
private abbrev PB := encPair C (encPair M B)
private abbrev PQ := encPair PB ST
private abbrev TL := encList ST

theorem deck_poly : ComputableInPolyTime deck C M := map (map (fst N B))

theorem neighbors_poly : ComputableInPolyTime neighbors (encPair M N) V := by
  let input := encPair M N
  have pick := contains (snd input V) (fst input V).snd'
  have selected := filterWithInput (encIn := input) (encA := V)
    (test := fun (q : Rows × Nat) r => r.contains q.2) (fst M N) pick
  exact (flatten N).comp selected

theorem rowPath_poly : ComputableInPolyTime rowPath RW B := by
  let outer := encPair RW N
  let outerQuery := fst RW N
  let innerQuery := (fst outer N).fst'
  let x := snd RW N
  let before := contains outerQuery.snd'.snd'.fst' x
  have distinct := bool_not.comp (beq (fst outer N).snd' (snd outer N))
  have after := contains innerQuery.snd'.snd'.snd' (snd outer N)
  have later := anyWithInput (encIn := outer)
    (test := fun (p : RowPath × Nat) y => p.2 != y && p.1.2.2.2.contains y)
    outerQuery.fst' (bool_and' distinct after)
  have existsPath := anyWithInput (encIn := RW)
    (test := fun (q : RowPath) x => q.2.2.1.contains x &&
      q.1.any (fun y => x != y && q.2.2.2.contains y)) (fst V Options) (bool_and' before later)
  exact bool_and' (contains (fst V Options) (snd V Options).fst') existsPath

theorem paths_poly : ComputableInPolyTime paths PW B :=
  anyWithInput (test := fun (q : Paths) r => rowPath (r,q.2)) (fst M Options)
    (rowPath_poly.comp ((snd PW V).prod (fst PW V).snd'))

private theorem context_rows_poly : ComputableInPolyTime contextOfRows (encPair M T) CT := by
  let rows := fst M T
  let tags := snd M T
  let u := neighbors_poly.comp (rows.prod tags.fst')
  let v := neighbors_poly.comp (rows.prod tags.snd'.fst')
  let w := neighbors_poly.comp (rows.prod tags.snd'.snd')
  exact rows.prod (tags.prod (u.prod (v.prod w)))

theorem context_poly : ComputableInPolyTime context BQ CT :=
  context_rows_poly.comp ((deck_poly.comp (fst C T)).prod (snd C T))

theorem fromContext_poly : ComputableInPolyTime fromContext CT B := by
  let rows := fst M (encPair T Neighbors)
  let tag := (snd M (encPair T Neighbors)).fst'
  let near := (snd M (encPair T Neighbors)).snd'
  let u := near.fst'
  let v := near.snd'.fst'
  let w := near.snd'.snd'
  let a := paths_poly.comp (rows.prod (tag.fst'.prod (v.prod w)))
  let b := paths_poly.comp (rows.prod (tag.snd'.fst'.prod (u.prod w)))
  let c := paths_poly.comp (rows.prod (tag.snd'.snd'.prod (u.prod v)))
  exact bool_or' a (bool_or' b c)

theorem separated_poly : ComputableInPolyTime separated CT B := by
  let tag := (snd M (encPair T Neighbors)).fst'
  let near := (snd M (encPair T Neighbors)).snd'
  let pair₁ := contains near.fst' tag.snd'.fst'
  let pair₂ := contains near.fst' tag.snd'.snd'
  let pair₃ := contains near.snd'.fst' tag.snd'.snd'
  exact bool_not.comp (bool_or' pair₁ (bool_or' pair₂ pair₃))

private theorem tag_names_poly : ComputableInPolyTime tagNames ST T := by
  let pins := id' (encIn := ST)
  exact pins.fst'.fst'.prod (pins.snd'.fst'.fst'.prod pins.snd'.snd'.fst')

private theorem project_poly : ComputableInPolyTime project SQ BQ :=
  (fst C ST).prod (tag_names_poly.comp (snd C ST))

theorem stop_poly : ComputableInPolyTime stop SQ B := by
  let pre := bool_and' (bool_not.comp fromContext_poly) separated_poly
  let canSkip := pre.comp (context_poly.comp project_poly)
  let shape := shapeCheck_poly.comp (fst C ST)
  apply (canSkip.ite shape (const false)).of_enc_eq
  intro q
  cases h : (!fromContext (context (project q)) && separated (context (project q))) <;> simp [stop,h]

private theorem query_poly : ComputableInPolyTime query SQ (encPair C R) := by
  let pins := snd C ST
  let row := cons' pins.fst' (cons' pins.snd'.fst' (cons' pins.snd'.snd' (const [])))
  exact (fst C ST).prod row

theorem screened_poly : ComputableInPolyTime screened SQ B :=
  stop_poly.ite (const false) (trial_poly.comp query_poly)

private theorem prepare_poly : ComputableInPolyTime prepare C PB :=
  id'.prod (deck_poly.prod shapeCheck_poly)

private theorem prepared_probe_poly : ComputableInPolyTime preparedProbe PQ B := by
  let board := fst PB ST
  let pins := snd PB ST
  let frame := context_rows_poly.comp (board.snd'.fst'.prod (tag_names_poly.comp pins))
  let pre := bool_and' (bool_not.comp fromContext_poly) separated_poly
  let skip := bool_and' (pre.comp frame) board.snd'.snd'
  let check := trial_poly.comp (query_poly.comp (board.fst'.prod pins))
  exact skip.ite (const false) check

theorem checkMany_poly : ComputableInPolyTime checkMany (encPair C TL) (encList B) := by
  let pack := (prepare_poly.comp (fst C TL)).prod (snd C TL)
  have steps : ComputableInPolyTime (fun p : Prepared × List SignedTriple =>
      p.2.map fun t => preparedProbe (p.1,t)) (encPair PB TL) (encList B) :=
    mapWithInput (f := fun (p : Prepared × List SignedTriple) t => preparedProbe (p.1,t))
      (snd PB TL) (prepared_probe_poly.comp ((fst (encPair PB TL) ST).fst'.prod (snd (encPair PB TL) ST)))
  exact steps.comp pack

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe
