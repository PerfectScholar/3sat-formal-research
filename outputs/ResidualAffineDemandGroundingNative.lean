import ResidualAffineDemandGrounding

namespace CanonicalResidual.AffineHallDemands.DemandGrounding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin PinSummary.ExteriorScope ProjectionWidth BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev J := encPair M (encPair C R)
private abbrev O := encOption encBool
private abbrev A := encPair L O
private abbrev As := encList A

set_option maxHeartbeats 950000

theorem prepare_poly : ComputableInPolyTime prepare M J :=
  id'.prod ((consequence_table_poly.prod GuardImplicationTable.vertices_poly).comp Relaxation.binary_frame_poly)

theorem forced_poly : ComputableInPolyTime (fun p : Job × Literal Nat => forced p.1 p.2) (encPair J L) R := by
  let x := fst (encPair J L) L
  let m := snd (encPair J L) L
  let flip := m.fst'.prod (bool_not.comp m.snd')
  have input := cons' x.snd' (cons' flip (const (encOut := R) []))
  have blocked := BinaryAffine.blocked_poly.comp (x.fst'.snd'.fst'.prod input)
  have extra := filterWithInput (test := fun (p : Job × Literal Nat) m => BinaryAffine.blocked p.1.2.1 [p.2,Unate.flip m])
    (fst J L).snd'.snd' blocked
  exact cons' (snd J L) extra

theorem grounded_poly : ComputableInPolyTime (fun p : Job × Literal Nat => grounded p.1 p.2) (encPair J L) M :=
  ContextGround.rewrite_poly.comp ((fst J L).fst'.prod forced_poly)

private theorem narrow_row_poly : ComputableInPolyTime Split.narrowRow E encBool :=
  unary_le' ((length_list encNat).comp (encAffineEquation_vars_polyTime encNat (id' (encIn := E))))
    (const (encOut := encUnary) 2)

private theorem narrow_clause_poly : ComputableInPolyTime AffineBinaryAbsorption.binary R encBool :=
  unary_le' (length_list L) (const (encOut := encUnary) 2)

theorem thin_poly : ComputableInPolyTime thin M encBool := by
  have affine := allWithInput (test := fun (_ : Mixed) (e : AffineEquation Nat) => Split.narrowRow e)
    (fst G C) (narrow_row_poly.comp (snd M E))
  have ordinary := allWithInput (test := fun (_ : Mixed) (r : Clause Nat) => AffineBinaryAbsorption.binary r)
    (snd G C) (narrow_clause_poly.comp (snd M R))
  exact bool_and' affine ordinary

theorem inspect_poly : ComputableInPolyTime inspect M O := by
  have query := listAppend' Relaxation.binary_frame_poly (Cofactor.AffineHorn.asCNF_poly.comp Relaxation.narrow_board_poly)
  have binary := TwoSAT.computableInPolyTime_solve.comp query
  have exactBranch := thin_poly.ite (const (encOut := O) (some true)) (const none)
  exact binary.ite exactBranch (const (some false))

theorem phase_poly : ComputableInPolyTime (fun p : Job × Literal Nat => phase p.1 p.2) (encPair J L) O :=
  inspect_poly.comp grounded_poly

theorem demand_rows_poly : ComputableInPolyTime demandRows M C :=
  listAppend' (demands_poly.comp (fst G C)) ((filter (bool_not.comp narrow_clause_poly)).comp (snd G C))

theorem catalogue_poly : ComputableInPolyTime catalogue C R := (AutarkyProfile.dedup_poly L).comp (flatten L)

attribute [local irreducible] phase

theorem reports_poly : ComputableInPolyTime (fun p : Job × CNF Nat => reports p.1 p.2) (encPair J C) As := by
  let D := encPair J C
  let x := fst D L
  let l := snd D L
  have step := ComputableInPolyTime.comp (encIn := encPair D L) (encMid := encPair J L) (encOut := O)
    (f := fun p : Job × Literal Nat => phase p.1 p.2)
    (g := fun p : (Job × CNF Nat) × Literal Nat => (p.1.1,p.2)) phase_poly (x.fst'.prod l)
  exact mapWithInput (f := fun (p : Job × CNF Nat) l => (l,phase p.1 l))
    (catalogue_poly.comp (snd J C)) (l.prod step)

theorem verdict_poly : ComputableInPolyTime (fun p : CNF Nat × Reports => verdict p.1 p.2) (encPair C As) O := by
  let S := encPair C As
  let r := snd S A
  have yes := anyWithInput (test := fun (_ : CNF Nat × Reports) r => r.2 == some true)
    (snd C As) (beq r.snd' (const (encOut := O) (some true)))
  let x := fst (encPair S R) L
  let l := snd (encPair S R) L
  have absent := contains x.fst'.snd' (l.prod (const (encOut := O) (some false)))
  have all := allWithInput (test := fun (p : (CNF Nat × Reports) × Clause Nat) l => p.1.2.contains (l,some false))
    (snd S R) absent
  have no := anyWithInput (test := fun (p : CNF Nat × Reports) r => r.all (fun l => p.2.contains (l,some false)))
    (fst C As) all
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem scan_poly : ComputableInPolyTime scan M O := by
  let input := prepare_poly.prod demand_rows_poly
  have answer := verdict_poly.comp ((snd J C).prod reports_poly)
  exact (answer.comp input).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt M O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly inspect_poly scan_poly

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (PairFeedback.solve_cnf_poly rank cap held width)

end CanonicalResidual.AffineHallDemands.DemandGrounding
