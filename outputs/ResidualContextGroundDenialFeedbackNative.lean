import ResidualContextGroundDenialFeedback

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath PinSummary.ExteriorScope
open SharedAffineDenialReplay (Book Cut encBook encCut)

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev Ns := encList N
private abbrev M := encPair G C
private abbrev T := GuardImplicationTable.encRows
private abbrev A := GuardImplicationTable.encOracle
private abbrev V := encPair encBook (encPair R T)
private abbrev Q := encPair V R

set_option maxHeartbeats 1650000
attribute [local irreducible] GuardImplicationTable.build SharedAffineDenialReplay.build
  SharedAffineDenialReplay.condition SharedAffineDenialReplay.survives Conditioned.core
  Conditioned.attempt Conditioned.solveCNF Raw.decode tick close refutes

theorem exclusions_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Clause Nat × Literal Nat => exclusions p.1 p.2.1 p.2.2)
    (encPair A (encPair R L)) R := by
  let X := encPair A (encPair R L)
  let p := fst X L
  let v := snd X L
  let test := GuardImplicationTable.precedes_poly.comp (p.fst'.prod (p.snd'.snd'.prod v))
  have restrict := filterWithInput
    (test := fun (p : GuardImplicationTable.Oracle × Clause Nat × Literal Nat) v =>
      GuardImplicationTable.precedes p.1 p.2.2 v) ((snd A (encPair R L)).fst') test
  have flip : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact (map flip).comp restrict

private theorem record_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Clause Nat =>
      GuardImplicationTable.recordRows p.2 (exclusions p.1 p.2))
    (encPair A R) T := by
  let x := fst (encPair A R) L
  let v := snd (encPair A R) L
  let fill := exclusions_poly.comp (x.fst'.prod (x.snd'.prod v))
  exact mapWithInput (f := fun (p : GuardImplicationTable.Oracle × Clause Nat) l =>
    (l,exclusions p.1 p.2 l)) (snd A R) (v.prod fill)

private theorem frameCatalog_poly : ComputableInPolyTime AffineFrameConsequences.catalog C G := by
  let support := AffineWidthTwo.supports_poly.comp (CNF.computableInPolyTime_distinctVars N)
  exact flatMapWithInput (f := fun (_ : CNF Nat) ns => AffineWidthTwo.alternatives ns) support
    (AffineWidthTwo.alternatives_poly.comp (snd C Ns))

private theorem checkEq_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × AffineEquation Nat => AffineFrameConsequences.entailsEquation p.1 p.2)
    (encPair A E) B := by
  let input := encPair A E
  let rows := Cofactor.AffineHorn.asCNF_poly.comp (cons' (snd A E) (const []))
  let test := BinaryFrameMonomials.SharedProjection.clauseCheck_poly.comp
    ((fst input R).fst'.prod (snd input R))
  have same (o : GuardImplicationTable.Oracle) (r : Clause Nat) :
      BinaryFrameMonomials.SharedProjection.clauseCheck o r = AffineFrameConsequences.entailsRow o r := by
    rcases r with _ | ⟨l,_ | ⟨k,rest⟩⟩ <;> rfl
  have all := allWithInput
    (test := fun (p : GuardImplicationTable.Oracle × AffineEquation Nat) r =>
      BinaryFrameMonomials.SharedProjection.clauseCheck p.1 r) rows test
  exact all.of_enc_eq (fun _ => by simp only [AffineFrameConsequences.entailsEquation,Function.comp_apply,same])

private theorem cached_core_poly : ComputableInPolyTime
    (fun p : Mixed × CNF Nat × GuardImplicationTable.Oracle => cachedCore p.1 p.2.1 p.2.2)
    (encPair M (encPair C A)) G := by
  let data := encPair C A
  let info := snd M data
  let catalog := frameCatalog_poly.comp info.fst'
  let query := encPair A G
  let q := fst query E
  let tail := snd query E
  let select := filterWithInput
    (test := fun (p : GuardImplicationTable.Oracle × XORSAT.System) e => AffineFrameConsequences.entailsEquation p.1 e)
    (snd A G) (checkEq_poly.comp (q.fst'.prod tail))
  let summary := select.comp (info.snd'.prod catalog)
  let source := fst M data
  let names := (CNF.computableInPolyTime_distinctVars N).comp source.snd'
  have zeros : ComputableInPolyTime Conditioned.zeroLabel N E :=
    encAffineEquation_mk_polyTime N (cons' id' (cons' id' (const (encOut := Ns) []))) (const false)
  exact listAppend' (listAppend' source.fst' summary) ((map zeros).comp names)

theorem prepare_poly : ComputableInPolyTime prepare M V := by
  let frame := Relaxation.binary_frame_poly
  let data := encPair C A
  let pack := id'.prod ((id'.prod GuardImplicationTable.build_poly).comp frame)
  let base := SharedAffineDenialReplay.build_poly.comp cached_core_poly
  let read := snd M data
  let book := read.snd'.prod (GuardImplicationTable.vertices_poly.comp read.fst')
  let entries := (snd A R).prod record_poly
  exact ((base.prod (entries.comp book)).comp pack).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : (Env × Clause Nat) × Clause Nat => tick p.1.1 p.1.2 p.2)
    (encPair Q R) R := by
  let IO := encPair Q R
  let CutState := encPair IO encCut
  let input := fst Q R
  let assumptions := listAppend' input.snd' (snd Q R)
  let t := SharedAffineDenialReplay.condition_poly.comp (input.fst'.fst'.prod assumptions)
  let current := fst IO encCut
  let e := fst CutState L
  let outer := e.fst'
  let env := outer.fst'.fst'
  let literal := snd CutState L
  let read := GuardImplicationTable.read_poly.comp (env.snd'.snd'.prod literal)
  let live := SharedAffineDenialReplay.survives_poly.comp (env.fst'.prod (e.snd'.prod read))
  let test := bool_or' (contains outer.snd' literal) (bool_not.comp live)
  have scan := filterWithInput
    (test := fun (p : ((Env × Clause Nat) × Clause Nat) × Cut) l =>
      p.1.2.contains l || !SharedAffineDenialReplay.survives p.1.1.1.1 p.2
        (GuardImplicationTable.read p.1.1.1.2.2 l))
    current.fst'.fst'.snd'.fst' test
  exact (scan.comp (id'.prod t)).of_enc_eq (fun _ => by rw [tick]; rfl)

theorem close_poly : ComputableInPolyTime (fun p : Env × Clause Nat => close p.1 p.2) Q R := by
  let pool := (fst V R).snd'.fst'
  let fuel := (length_list L).comp pool
  let bound (p : Env × Clause Nat) := (R p.1.2.1).length
  let good (p : Env × Clause Nat) (_ : Nat) (known : Clause Nat) := known.Sublist p.1.2.1
  have iter := (iterateWith_spec (step := fun (p : Env × Clause Nat) => tick p.1 p.2)
    (id' (encIn := Q)) fuel (const (encOut := R) []) tick_poly good
    (fun _ => List.nil_sublist _) (fun p _ known _ _ => tick_sublist p.1 p.2 known)
    (size := bound) pool.polyBounded_length (fun _ _ _ _ h => length_encList_sublist L h)).1
  exact iter.of_enc_eq (fun _ => by rw [close]; rfl)

theorem refutes_poly : ComputableInPolyTime (fun p : Env × Clause Nat => refutes p.1 p.2) Q B := by
  let b := fst V R
  have args : ComputableInPolyTime (fun p : Env × Clause Nat => (p.1.1,p.2 ++ close p.1 p.2))
      Q (encPair encBook R) := b.fst'.prod (listAppend' (snd V R) close_poly)
  let t := ComputableInPolyTime.comp (encIn := Q) (encMid := encPair encBook R) (encOut := encCut)
    SharedAffineDenialReplay.condition_poly args
  let reject := bool_not.comp
    (SharedAffineDenialReplay.survives_poly.comp (b.fst'.prod (t.prod (const (encOut := R) []))))
  exact reject.of_enc_eq (fun _ => by rw [refutes]; rfl)

theorem prune_with_poly : ComputableInPolyTime (fun p : Env × Mixed => pruneWith p.1 p.2) (encPair V M) M := by
  let f := snd V M
  let input := fst (encPair V M) R
  let row := snd (encPair V M) R
  let dropTest := bool_and' (Prune.ternary_poly.comp row) (refutes_poly.comp (input.fst'.prod row))
  have keep := filterWithInput (test := fun (p : Env × Mixed) r => !drop p.1 r) f.snd' (bool_not.comp dropTest)
  exact f.fst'.prod keep

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O := by
  let inputs := prepare_poly.prod (id' (encIn := M))
  let early := refutes_poly.comp ((fst V M).prod (const (encOut := R) []))
  let finish := (Conditioned.attempt_poly rank cap held width).comp prune_with_poly
  exact ((early.ite (const (some false)) finish).comp inputs).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (Conditioned.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback
