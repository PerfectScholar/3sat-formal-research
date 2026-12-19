import ResidualContextGroundSeparatorPairRelaxation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev P := encList M
private abbrev Names := encPair N N
private abbrev Bits := encPair B B
private abbrev Q := encPair M Names
private abbrev H := encPair O O
private abbrev Profile := encPair H H

set_option maxHeartbeats 1700000
attribute [local irreducible] Pair.packets Pair.pieces Factor.collect refutes collect side profile learn
  observe Raw.decode Quotient.Closure.solveCNF Quotient.Closure.attempt

theorem binary_frame_poly : ComputableInPolyTime binaryFrame M C := by
  have short : ComputableInPolyTime AffineBinaryAbsorption.binary R B :=
    unary_le' (length_list L) (const (encOut := encUnary) 2)
  exact (filter short).comp (snd G C)

theorem narrow_board_poly : ComputableInPolyTime narrowBoard M G := by
  have short : ComputableInPolyTime Split.narrowRow E B := unary_le'
    ((length_list N).comp (encAffineEquation_vars_polyTime N (id' (encIn := E)))) (const (encOut := encUnary) 2)
  exact (filter short).comp (fst G C)

theorem refutes_poly : ComputableInPolyTime refutes M B := by
  let src := fst M C
  let base := snd M C
  let small := Cofactor.AffineHorn.asCNF_poly.comp (narrow_board_poly.comp src)
  let binary := TwoSAT.computableInPolyTime_solve.comp (listAppend' base small)
  let ambient := listAppend' src.fst' (AffineFrameConsequences.hull_poly.comp base)
  let rejected := bool_not.comp (XORSAT.computableInPolyTime_solve.comp ambient)
  exact ((binary.ite rejected (const true)).comp ((id' (encIn := M)).prod binary_frame_poly)).of_enc_eq
    (fun _ => by rw [refutes]; rfl)

theorem collect_poly (rank cap held width : Nat) : ComputableInPolyTime (collect rank cap held width) P O := by
  let earlier := anyWithInput (test := fun (_ : List Mixed) s => refutes s) id' (refutes_poly.comp (snd P M))
  exact (earlier.ite (const (some false)) (Factor.collect_poly rank cap held width)).of_enc_eq
    (fun _ => by rw [collect])

theorem side_poly (rank cap held width : Nat) : ComputableInPolyTime
    (fun p : TwoCut.Pins × List Mixed × Pair.Bits => side rank cap held width p.1 p.2.1 p.2.2)
    (encPair Names (encPair P Bits)) O :=
  ((collect_poly rank cap held width).comp Pair.pieces_poly).of_enc_eq (fun _ => by rw [side]; rfl)

theorem profile_poly (rank cap held width : Nat) : ComputableInPolyTime (profile rank cap held width) Q Profile := by
  let names := fst Names P
  let ps := snd Names P
  let lookup (b : Pair.Bits) := (side_poly rank cap held width).comp (names.prod (ps.prod (const (encOut := Bits) b)))
  have four := ((lookup (false,false)).prod (lookup (false,true))).prod ((lookup (true,false)).prod (lookup (true,true)))
  exact (four.comp ((snd M Names).prod Pair.packets_poly)).of_enc_eq (fun _ => by rw [profile]; rfl)

theorem observe_poly (rank cap held width : Nat) : ComputableInPolyTime (observe rank cap held width) Q C :=
  (Pair.emit_poly.comp ((snd M Names).prod (profile_poly rank cap held width))).of_enc_eq (fun _ => by rw [observe]; rfl)

theorem learn_poly (rank cap held width : Nat) : ComputableInPolyTime (learn rank cap held width) M C :=
  (flatMapWithInput (f := fun (s : Mixed) p => observe rank cap held width (s,p))
    (Pair.ordered_pairs_poly.comp Split.candidates_poly) (observe_poly rank cap held width)).of_enc_eq
    (fun _ => by rw [learn]; rfl)

theorem enrich_poly (rank cap held width : Nat) : ComputableInPolyTime (enrich rank cap held width) M M :=
  (fst G C).prod (listAppend' (snd G C) (learn_poly rank cap held width))

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O :=
  (Quotient.Closure.attempt_poly rank cap held width).comp (enrich_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Quotient.Closure.solve_cnf_poly rank cap held width)
    ((attempt_poly rank cap held width).comp Raw.decode_poly)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation
