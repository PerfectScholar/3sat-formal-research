import ResidualAffinePositiveHornDefects

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open Cofactor.HornBlock (localClause)
open CanonicalResidual.PinSummary.MomentBall (selections_poly)
open Conditioned.Shared.Absorbed.PrivateGroupProjection (image_poly)

set_option maxHeartbeats 1750000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev H := encPair C K
private abbrev S := encPair G H
private abbrev O := encOption B

theorem prepare_poly : ComputableInPolyTime prepare Q Q := by
  let seen := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let projected := image_poly.comp ((fst G C).prod seen)
  let basis := AffineRelativeBasis.select_poly.comp ((const (encOut := G) []).prod projected)
  exact basis.prod (snd G C)

theorem private_names_poly : ComputableInPolyTime privateNames Q K := by
  let seen := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let known := AffineRows.labels_poly.comp (fst G C)
  let check := bool_not.comp (contains (known.comp (fst Q N)) (snd Q N))
  exact filterWithInput (test := fun (q : Mixed) v => !(XORSAT.labels q.1).contains v) seen check

private theorem local_clause_poly : ComputableInPolyTime
    (fun p : Names × Clause Nat => localClause p.1 p.2) (encPair K R) R :=
  filterWithInput (snd K R) (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst')

private theorem forced_poly : ComputableInPolyTime forced Q C := by
  let lits := (flatten L).comp (snd G C)
  let pick := filterWithInput (test := fun (q : Mixed) (l : Literal Nat) =>
    !(privateNames q).contains l.1) lits
    (bool_not.comp (contains (private_names_poly.comp (fst Q L)) (snd Q L).fst'))
  exact (map (cons' (id' (encIn := L)) (const ([] : Clause Nat)))).comp pick

theorem orientation_poly : ComputableInPolyTime orientation Q C := by
  let rows := mapWithInput (f := fun (q : Mixed) c => localClause (privateNames q) c) (snd G C)
    (local_clause_poly.comp ((private_names_poly.comp (fst Q R)).prod (snd Q R)))
  exact listAppend' (Cofactor.HornBlock.Orientation.checks_poly.comp rows) forced_poly

private theorem shift_poly : ComputableInPolyTime
    (fun p : CNF Nat × Eqn => shift (TwoSAT.assignment p.1) p.2) (encPair C E) E := by
  let row := snd C E
  let mask := TwoSAT.computableInPolyTime_assignment.comp ((fst (encPair C E) N).fst'.prod (snd (encPair C E) N))
  let values := mapWithInput (f := fun (p : CNF Nat × Eqn) v => !(TwoSAT.assignment p.1 v))
    (encAffineEquation_vars_polyTime N row) (bool_not.comp mask)
  let parity := ColourApexFold.SignedPairs.sum_bool_poly.comp values
  let rhs := bool_xor.comp ((encAffineEquation_rhs_polyTime N row).prod parity)
  exact encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N row) rhs

theorem paint_poly : ComputableInPolyTime
    (fun q : Mixed => paint q (TwoSAT.assignment (orientation q))) Q S := by
  let rows := mapWithInput (f := fun (q : Mixed) e => shift (TwoSAT.assignment (orientation q)) e)
    (fst G C) (shift_poly.comp ((orientation_poly.comp (fst Q E)).prod (snd Q E)))
  let formula := (PolarityChange.formula_poly TwoSAT.computableInPolyTime_assignment).comp
    (orientation_poly.prod (snd G C))
  exact rows.prod (formula.prod private_names_poly)

theorem candidate_poly : ComputableInPolyTime
    (fun p : State × Names => candidate p.1 p.2) (encPair S K) B := by
  let board := (fst S K).fst'
  let ds := snd S K
  let shape := (fst S K).snd'
  let packet := (board.prod (const (encOut := encList (encList K)) ([] : Menus))).prod ds
  have affine : ComputableInPolyTime
      (fun p : State × Names => AffineRows.test p.1.1 (assignment p.2)) (encPair S K) B := by
    refine (PositiveDefects.check_poly.comp packet).of_enc_eq (fun p => congrArg B ?_)
    apply Bool.eq_iff_iff.mpr
    change AffineRows.test p.1.1 (assignment p.2) = true ↔
      PositiveDefects.check (p.1.1,([] : Menus)) p.2 = true
    rw [AffineRows.test_exact,PositiveDefects.check_exact]
    simp [satisfied]
  let horn := HornSAT.computableInPolyTime_solve.comp (Cofactor.HornBlock.residual_poly.comp (shape.prod ds))
  exact bool_and' affine horn

theorem search_poly (cap : Nat) : ComputableInPolyTime (search cap) S B := by
  let ds := (selections_poly cap).comp (AffineRows.labels_poly.comp (fst G H))
  exact anyWithInput (test := candidate) ds candidate_poly

theorem process_poly (cap : Nat) : ComputableInPolyTime (process cap) Q O := by
  let within := unary_le' ((length_list E).comp (fst G C)) (const (encOut := encUnary) cap)
  let orient := TwoSAT.computableInPolyTime_solve.comp orientation_poly
  let answer := (optionSome B).comp ((search_poly cap).comp paint_poly)
  exact (within.ite (orient.ite answer (const none)) (const none)).of_enc_eq
    (fun _ => by simp [process])

theorem runMixed_poly (cap : Nat) : ComputableInPolyTime (runMixed cap) Q O :=
  (XORSAT.computableInPolyTime_solve.comp (fst G C)).ite
    ((process_poly cap).comp prepare_poly) (const (some false))

theorem extractFrom_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => extractFrom p.1 p.2)
    (encPair C C) Q := by
  let board := AffineCertificate.extract_poly.comp (snd C C)
  let packet := board.prod (fst C C)
  exact board.prod (AffineAbsorption.retain_poly.comp packet)

theorem extract_poly : ComputableInPolyTime extract C Q := by
  let onlyThree := decide_eq' (length_list L) (const (encOut := encUnary) 3)
  exact extractFrom_poly.comp ((id' (encIn := C)).prod (filter onlyThree))

theorem runCNF_poly (cap : Nat) : ComputableInPolyTime (runCNF cap) C O := by
  let first := (runMixed_poly cap).comp extract_poly
  let other := (runMixed_poly cap).comp (extractFrom_poly.comp ((id' (encIn := C)).prod id'))
  exact (optionIsSome first).ite first other

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects.OrientedHorn
