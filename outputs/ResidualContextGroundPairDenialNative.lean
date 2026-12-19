import ResidualContextGroundPairDenial

namespace CanonicalResidual.AffinePairReplay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open XORSAT.Dense (encRow encSystem encInput)
open scoped Cslib.Complexity.XORSAT.Dense
open SharedAffineDenialReplay (Book Cut encBook encCut)

private abbrev N := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow

set_option maxHeartbeats 1200000
attribute [local irreducible] AffineSharedElimination.replay

theorem remainder_poly : ComputableInPolyTime (fun p : Cut × System => remainder p.1 p.2)
    (encPair encCut encSystem) encSystem := by
  let context := fst (encPair encCut encSystem) encRow
  let row := snd (encPair encCut encSystem) encRow
  exact mapWithInput (f := fun (p : Cut × System) e => AffineSharedElimination.replay p.1.1 e)
    (snd encCut encSystem) (AffineSharedElimination.replay_poly.comp (context.fst'.fst'.prod row))

theorem under_poly : ComputableInPolyTime (fun p : Book × Cut × Clause Nat => under p.1 p.2.1 p.2.2)
    (encPair encBook (encPair encCut R)) encSystem := by
  let out := snd encBook (encPair encCut R)
  let pins := SharedAffineDenialReplay.pins_poly.comp ((fst encBook (encPair encCut R)).prod out.snd')
  exact remainder_poly.comp (out.fst'.prod pins)

theorem accepts_poly : ComputableInPolyTime (fun p : Nat × Cut × System => accepts p.1 p.2.1 p.2.2)
    (encPair N (encPair encCut encSystem)) B := by
  let rest := snd N (encPair encCut encSystem)
  let width := fst N (encPair encCut encSystem)
  have mk : ComputableInPolyTime (fun p : Nat × System => (⟨p.1,p.2⟩ : XORSAT.Dense.Input))
      (encPair N encSystem) encInput := by fun_prop
  let localSAT := XORSAT.Dense.computableInPolyTime_decide.comp (mk.comp (width.prod (remainder_poly.comp rest)))
  exact bool_and' rest.fst'.snd' localSAT

theorem live_poly : ComputableInPolyTime (fun p : Book × Cut × Cut × System => live p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encBook (encPair encCut (encPair encCut encSystem))) B := by
  let X := encPair encCut (encPair encCut encSystem)
  let b := fst encBook X
  let rest := snd encBook X
  exact bool_and' (bool_and' b.snd'.fst' rest.fst'.snd') (accepts_poly.comp (b.fst'.prod rest.snd'))

end CanonicalResidual.AffinePairReplay

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath PinSummary.ExteriorScope
open XORSAT.Dense (encSystem)
open SharedAffineDenialReplay (Book Cut encBook encCut)

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev T := GuardImplicationTable.encRows
private abbrev V := encPair encBook (encPair R T)
private abbrev P := encPair L encSystem
private abbrev Ps := encList P
private abbrev Q := encPair V R

set_option maxHeartbeats 1400000
attribute [local irreducible] AffineSharedElimination.scan AffinePairReplay.under
  AffinePairReplay.live Feedback.close Feedback.prepare Feedback.refutes Feedback.attempt Feedback.solveCNF
  SharedAffineDenialReplay.condition Raw.decode

private theorem deny_pair_poly : ComputableInPolyTime (fun p : Literal Nat × Literal Nat => denyPair p.1 p.2)
    (encPair L L) R := by
  have flip : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

theorem cached_poly : ComputableInPolyTime (fun p : Feedback.Env × Cut × Literal Nat => cached p.1 p.2.1 p.2.2)
    (encPair V (encPair encCut L)) P := by
  let e := fst V (encPair encCut L)
  let later := snd V (encPair encCut L)
  let row := GuardImplicationTable.read_poly.comp (e.snd'.snd'.prod later.snd')
  exact later.snd'.prod (AffinePairReplay.under_poly.comp (e.fst'.prod (later.fst'.prod row)))

theorem emit_poly : ComputableInPolyTime
    (fun p : Book × Cut × Priced × List Priced => emit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encBook (encPair encCut (encPair P Ps))) C := by
  let parts := encPair encCut (encPair P Ps)
  let book := fst encBook parts
  let rest := snd encBook parts
  let branch := AffineSharedElimination.scan_poly.comp (book.fst'.prod rest.snd'.fst'.snd')
  let payload := encPair encBook (encPair encCut (encPair encCut (encPair L Ps)))
  let head := fst payload P
  let candidate := snd payload P
  let pass := AffinePairReplay.live_poly.comp
    (head.fst'.prod (head.snd'.fst'.prod (head.snd'.snd'.fst'.prod candidate.snd')))
  have filtered := filterWithInput
    (test := fun (p : Book × Cut × Cut × Literal Nat × List Priced) (r : Priced) =>
      !AffinePairReplay.live p.1 p.2.1 p.2.2.1 r.2)
    ((snd encBook (encPair encCut (encPair encCut (encPair L Ps)))).snd'.snd'.snd')
    (bool_not.comp pass)
  have mapRows := mapWithInput
    (f := fun (p : Book × Cut × Cut × Literal Nat × List Priced) (r : Priced) => denyPair p.2.2.2.1 r.1)
    filtered (deny_pair_poly.comp (head.snd'.snd'.snd'.fst'.prod candidate.fst'))
  let pack := book.prod (rest.fst'.prod (branch.prod (rest.snd'.fst'.fst'.prod rest.snd'.snd')))
  exact (mapRows.comp pack).of_enc_eq (fun _ => rfl)

theorem learned_poly : ComputableInPolyTime (fun p : Feedback.Env × Clause Nat => learned p.1 p.2) Q C := by
  let env := fst V R
  let pins := listAppend' (snd V R) Feedback.close_poly
  have query : ComputableInPolyTime (fun p : Feedback.Env × Clause Nat => (p.1.1,p.2 ++ Feedback.close p.1 p.2))
      Q (encPair encBook R) := env.fst'.prod pins
  let t := SharedAffineDenialReplay.condition_poly.comp query
  let view := encPair V encCut
  let ctx := fst view L
  let l := snd view L
  have rows := mapWithInput (f := fun (p : Feedback.Env × Cut) v => cached p.1 p.2 v)
    ((fst V encCut).snd'.fst') (cached_poly.comp (ctx.fst'.prod (ctx.snd'.prod l)))
  let packed := encPair encBook (encPair encCut Ps)
  let e := fst packed P
  let row := snd packed P
  have generate := flatMapWithInput (f := fun (p : Book × Cut × List Priced) left => emit p.1 p.2.1 left p.2.2)
    ((snd encBook (encPair encCut Ps)).snd')
    (emit_poly.comp (e.fst'.prod (e.snd'.fst'.prod (row.prod e.snd'.snd'))))
  let cache := ((fst V encCut).fst').prod ((snd V encCut).prod rows)
  exact (generate.comp (cache.comp (env.prod t))).of_enc_eq (fun _ => rfl)

private theorem conditioned_poly : ComputableInPolyTime
    (fun p : Feedback.Env × Mixed × Clause Nat => conditioned p.1 p.2.1 p.2.2)
    (encPair V (encPair M R)) M := by
  let p := fst V (encPair M R)
  let data := snd V (encPair M R)
  let append := listAppend' data.fst'.snd' (learned_poly.comp (p.prod data.snd'))
  exact data.fst'.fst'.prod append

theorem refutes_poly : ComputableInPolyTime (fun p : Feedback.Env × Mixed × Clause Nat => refutes p.1 p.2.1 p.2.2)
    (encPair V (encPair M R)) B := by
  let r := (snd V (encPair M R)).snd'
  exact Feedback.refutes_poly.comp ((Feedback.prepare_poly.comp conditioned_poly).prod r)

theorem prune_with_poly : ComputableInPolyTime (fun p : Feedback.Env × Mixed => pruneWith p.1 p.2) (encPair V M) M := by
  let data := snd V M
  let e := fst (encPair V M) R
  let r := snd (encPair V M) R
  let dropTest := bool_and' (Prune.ternary_poly.comp r) (refutes_poly.comp (e.fst'.prod (e.snd'.prod r)))
  have keep := filterWithInput (test := fun (p : Feedback.Env × Mixed) r => !drop p.1 p.2 r) data.snd'
    (bool_not.comp dropTest)
  exact data.fst'.prod keep

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O := by
  let inputs := Feedback.prepare_poly.prod (id' (encIn := M))
  let p := fst V M
  let data := snd V M
  let early := refutes_poly.comp (p.prod (data.prod (const (encOut := R) [])))
  let finish := (Feedback.attempt_poly rank cap held width).comp prune_with_poly
  exact ((early.ite (const (some false)) finish).comp inputs).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (Feedback.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial
