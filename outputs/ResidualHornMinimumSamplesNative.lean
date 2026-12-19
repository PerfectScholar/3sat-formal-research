import ResidualHornMinimumSamplesSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open Cofactor.HornBlock.Orientation (checks checks_poly)
open PositiveDefects.OrientedHorn (prepare_poly extract_poly extractFrom_poly)
open CanonicalResidual.PinSummary.MomentBall (selections_poly)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev O := encOption B

theorem branch_poly : ComputableInPolyTime (fun p : CNF Nat × Names => branch p.1 p.2)
    (encPair C K) C := by
  let one := cons' ((id' (encIn := N)).prod (const (encOut := B) true))
    (const (encOut := encList (encPair N B)) ([] : Clause Nat))
  exact listAppend' (fst C K) ((map one).comp (snd C K))

theorem missing_poly : ComputableInPolyTime (fun p : Equations × Names => missing p.1 p.2)
    (encPair G K) K := by
  let env := fst (encPair G K) N
  exact filterWithInput (test := fun (p : Equations × Names) v => !p.2.contains v)
    (AffineRows.labels_poly.comp (fst G K)) (bool_not.comp (contains env.snd' (snd (encPair G K) N)))

theorem candidate_poly : ComputableInPolyTime (fun p : Mixed × Names => candidate p.1 p.2)
    (encPair Q K) B := by
  let D := encPair Q K
  let create := branch_poly.comp ((fst Q K).snd'.prod (snd Q K))
  let state := encPair Q K
  let marks' := HornSAT.computableInPolyTime_forced.comp create
  let clean := ((fst D K).fst'.fst').prod (snd D K)
  let roster := missing_poly.comp clean
  let leastSat : ComputableInPolyTime
      (fun p : (Mixed × Names) × Names => (branch p.1.1.2 p.1.2).eval (TernaryTable.assignment p.2))
      (encPair state K) B :=
    CNF.computableInPolyTime_eval (encV := N) (create.comp (fst D K))
      (contains (fst (encPair state K) N).snd' (snd (encPair state K) N))
  let packet := (((fst D K).fst'.fst').prod (const (encOut := encList (encList K)) ([] : PositiveDefects.Menus))).prod roster
  let parity := PositiveDefects.check_poly.comp packet
  exact (bool_and' leastSat parity).comp ((id' (encIn := D)).prod marks')

theorem search_poly (cap : Nat) : ComputableInPolyTime (search cap) Q B := by
  let samples := (selections_poly cap).comp (AffineRows.labels_poly.comp (fst G C))
  exact anyWithInput (test := candidate) samples candidate_poly

private theorem shifted_poly : ComputableInPolyTime
    (fun p : CNF Nat × Eqn => shifted (TwoSAT.assignment p.1) p.2) (encPair C E) E := by
  let e := snd C E
  let read := TwoSAT.computableInPolyTime_assignment.comp ((fst (encPair C E) N).fst'.prod (snd (encPair C E) N))
  let bits := mapWithInput (f := fun (p : CNF Nat × Eqn) v => TwoSAT.assignment p.1 v)
    (encAffineEquation_vars_polyTime N e) read
  let parity := ColourApexFold.SignedPairs.sum_bool_poly.comp bits
  let rhs := bool_xor.comp ((encAffineEquation_rhs_polyTime N e).prod parity)
  exact (encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N e) rhs).of_enc_eq (fun p => by
    apply congrArg E
    simp [shifted,PositiveDefects.OrientedHorn.shift,Bool.add_eq_xor])

theorem paint_poly : ComputableInPolyTime
    (fun q : Mixed => paint q (TwoSAT.assignment (checks q.2))) Q Q := by
  let orient := checks_poly.comp (snd G C)
  let context := fst Q E
  let rows := mapWithInput (f := fun (q : Mixed) e => shifted (TwoSAT.assignment (checks q.2)) e)
    (fst G C) (shifted_poly.comp ((orient.comp context).prod (snd Q E)))
  let formula := (PolarityChange.formula_poly TwoSAT.computableInPolyTime_assignment).comp (orient.prod (snd G C))
  exact rows.prod formula

theorem process_poly (cap : Nat) : ComputableInPolyTime (process cap) Q O := by
  let room := unary_le' ((length_list E).comp (fst G C)) (const (encOut := encUnary) cap)
  let orient := TwoSAT.computableInPolyTime_solve.comp (checks_poly.comp (snd G C))
  let yes := (optionSome B).comp ((search_poly cap).comp paint_poly)
  exact (room.ite (orient.ite yes (const none)) (const none)).of_enc_eq (fun p => by simp [process])

theorem runMixed_poly (cap : Nat) : ComputableInPolyTime (runMixed cap) Q O :=
  (XORSAT.computableInPolyTime_solve.comp (fst G C)).ite
    ((process_poly cap).comp prepare_poly) (const (some false))

theorem runCNF_poly (cap : Nat) : ComputableInPolyTime (runCNF cap) C O := by
  let first := (runMixed_poly cap).comp extract_poly
  let other := (runMixed_poly cap).comp (extractFrom_poly.comp ((id' (encIn := C)).prod id'))
  exact (optionIsSome first).ite first other

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples
