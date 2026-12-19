import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGround
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextComponentNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption B
private abbrev Bs := encList B

set_option maxHeartbeats 750000
attribute [local irreducible] AffineSharedElimination.run ContextComponent.frameFacts

private theorem alternatives_poly : ComputableInPolyTime alternatives N R := by
  let v := id' (encIn := N)
  let lo := v.prod (const (encOut := B) false)
  let hi := v.prod (const (encOut := B) true)
  exact cons' lo (cons' hi (const (encOut := R) []))

theorem candidates_poly : ComputableInPolyTime candidates M R := by
  let names := AffineRows.labels_poly.comp (fst G C)
  exact flatMapWithInput names (alternatives_poly.comp (snd M N))

private theorem pin_row_poly : ComputableInPolyTime pinRow L E := by
  let vars := cons' (fst N B) (const (encOut := Ns) [])
  exact encAffineEquation_mk_polyTime N vars (snd N B)

private theorem selected_poly : ComputableInPolyTime selected (encPair R Bs) R :=
  (map (fst L B)).comp ((filter (snd L B)).comp (zip L B))

theorem plan_poly : ComputableInPolyTime plan M R := by
  let board := listAppend' (fst G C) (ContextComponent.frame_facts_poly.comp (snd G C))
  let input := encPair M R
  let orig := fst M R
  let pins := snd M R
  have request : ComputableInPolyTime (fun p : Mixed × Clause Nat => (ambient p.1,p.2.map pinRow))
      input (encPair G G) := (board.comp orig).prod ((map pin_row_poly).comp pins)
  let reports := (AffineSharedElimination.run_poly.comp request).snd'
  exact (selected_poly.comp ((pins.prod reports).comp (id'.prod candidates_poly))).of_enc_eq (fun _ => rfl)

private theorem contribution_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => contribution p.1 p.2) (encPair R N) B :=
  contains (fst R N) ((snd R N).prod (const (encOut := B) true))

private theorem assigned_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => assigned p.1 p.2) (encPair R N) B :=
  bool_or' contribution_poly (contains (fst R N) ((snd R N).prod (const (encOut := B) false)))

theorem reduce_row_poly :
    ComputableInPolyTime (fun p : Clause Nat × AffineEquation Nat => reduceRow p.1 p.2) (encPair R E) E := by
  let input := encPair R E
  let data := (fst input N).fst'.prod (snd input N)
  let ns := encAffineEquation_vars_polyTime N (snd R E)
  let rhs := encAffineEquation_rhs_polyTime N (snd R E)
  have kept := filterWithInput (test := fun (p : Clause Nat × AffineEquation Nat) v => !assigned p.1 v)
    ns (bool_not.comp (assigned_poly.comp data))
  have values := mapToBitsWithInput
    (f := fun (p : Clause Nat × AffineEquation Nat) v => contribution p.1 v) ns (contribution_poly.comp data)
  have shifted := bool_xor.comp (rhs.prod (XORSAT.computableInPolyTime_sum.comp values))
  exact encAffineEquation_mk_polyTime N kept shifted

theorem rewrite_poly :
    ComputableInPolyTime (fun p : Mixed × Clause Nat => rewrite p.1 p.2) (encPair M R) M := by
  let orig := fst M R
  let pins := snd M R
  let fromJob := fst (encPair M R) E
  let row := snd (encPair M R) E
  have rows := mapWithInput (f := fun p : Mixed × Clause Nat => reduceRow p.2) orig.fst'
    (reduce_row_poly.comp (fromJob.snd'.prod row))
  have units : ComputableInPolyTime ProjectedPins.units R C :=
    map (cons' (id' (encIn := L)) (const (encOut := R) []))
  let restricted := SemanticSupport.FloodClosure.restrictList_poly.comp (orig.snd'.prod pins)
  exact rows.prod (listAppend' (units.comp pins) restricted)

attribute [local irreducible] rewrite plan

set_option maxHeartbeats 3000000 in
theorem ground_poly : ComputableInPolyTime ground M M := by
  unfold ground
  have input : ComputableInPolyTime (fun s : Mixed => (s,plan s)) M (encPair M R) :=
    (id' (encIn := M)).prod plan_poly
  exact rewrite_poly.comp input

theorem prepare_poly : ComputableInPolyTime prepare M M := by
  have erase : ComputableInPolyTime (fun s : Mixed => AffineAbsorption.hidden (s,[])) M Ns :=
    AffineAbsorption.hidden_poly.comp ((id' (encIn := M)).prod (const (encOut := Ns) []))
  have projection : ComputableInPolyTime (fun s : Mixed => LocalRank.project s []) M M :=
    (AffineRows.project_poly.comp ((fst G C).prod erase)).prod (snd G C)
  exact ground_poly.comp projection

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O :=
  (Saturation.attempt_poly rank cap held width).comp prepare_poly

theorem attempt_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly rank cap held width) (ContextComponent.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
