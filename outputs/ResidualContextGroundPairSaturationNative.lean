import ResidualContextGroundPairSaturation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath PinSummary.ExteriorScope
open SharedAffineDenialReplay (encBook)

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev V := encPair encBook (encPair R GuardImplicationTable.encRows)
private abbrev P := encPair C (encPair M R)

set_option maxHeartbeats 1450000
attribute [local irreducible] Feedback.prepare Feedback.refutes PairDenial.learned PairDenial.attempt PairDenial.solveCNF
  Raw.decode

theorem pool_poly : ComputableInPolyTime pool M C := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp Relaxation.binary_frame_poly
  have exactWidth : ComputableInPolyTime square R B :=
    decide_eq' (length_list L) (const (encOut := encUnary) 2)
  exact (filter exactWidth).comp (GuardPrivate.catalog_poly.comp names)

theorem augment_poly : ComputableInPolyTime (fun p : Mixed × CNF Nat => augment p.1 p.2) (encPair M C) M :=
  ((fst M C).fst').prod (listAppend' ((fst M C).snd') (snd M C))

theorem additions_poly : ComputableInPolyTime
    (fun p : Mixed × Clause Nat × CNF Nat => additions p.1 p.2.1 p.2.2)
    (encPair M (encPair R C)) C := by
  let front := fst M (encPair R C)
  let rest := snd M (encPair R C)
  let merged := augment_poly.comp (front.prod rest.snd')
  exact PairDenial.learned_poly.comp ((Feedback.prepare_poly.comp merged).prod rest.fst')

theorem tick_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => tick p.1 p.2) (encPair P C) C := by
  let q := encPair P C
  let h := fst P C
  let known := snd P C
  let extra := additions_poly.comp (h.snd'.fst'.prod (h.snd'.snd'.prod known))
  let stage := encPair q C
  let input := fst stage R
  let row := snd stage R
  let test := bool_or' (contains input.fst'.snd' row) (contains input.snd' row)
  have filtered := filterWithInput
    (test := fun (p : (Plan × CNF Nat) × CNF Nat) r => p.1.2.contains r || p.2.contains r)
    ((fst q C).fst'.fst') test
  exact (filtered.comp (id'.prod extra)).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close P C := by
  let cs := fst C (encPair M R)
  let fuel := (length_list R).comp cs
  exact (iterateWith_spec
    (step := tick) (id' (encIn := P)) fuel (const (encOut := C) []) tick_poly
    (fun p _ known => known.Sublist p.1)
    (fun _ => List.nil_sublist _) (fun p _ known _ _ => tick_sublist p known)
    (size := fun p => (C p.1).length) cs.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist R h)).1

theorem refutes_with_poly : ComputableInPolyTime (fun p : Plan => refutesWith p.1 p.2.1 p.2.2) P B := by
  let rest := snd C (encPair M R)
  let ext := augment_poly.comp (rest.fst'.prod close_poly)
  exact Feedback.refutes_poly.comp ((Feedback.prepare_poly.comp ext).prod rest.snd')

theorem prune_with_poly : ComputableInPolyTime (fun p : CNF Nat × Mixed => pruneWith p.1 p.2) (encPair C M) M := by
  let data := snd C M
  let e := fst (encPair C M) R
  let r := snd (encPair C M) R
  let test := bool_and' (Prune.ternary_poly.comp r) (refutes_with_poly.comp (e.fst'.prod (e.snd'.prod r)))
  have keep := filterWithInput (test := fun (p : CNF Nat × Mixed) r => !drop p.1 p.2 r)
    data.snd' (bool_not.comp test)
  exact data.fst'.prod keep

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O := by
  let data := pool_poly.prod (id' (encIn := M))
  let early := refutes_with_poly.comp ((fst C M).prod ((snd C M).prod (const (encOut := R) [])))
  let finish := (PairDenial.attempt_poly rank cap held width).comp prune_with_poly
  exact ((early.ite (const (some false)) finish).comp data).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly rank cap held width).comp Raw.decode_poly)
    (PairDenial.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint
