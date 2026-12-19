import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsCoverage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

abbrev PinInput := Nat×Rows×List Nat
abbrev PI := encPair U (encPair Rs Us)

theorem homogeneous_poly : ComputableInPolyTime homogeneous Rs Rs :=
  map ((fst Is I).prod (const (encOut:=I) 0))

theorem valid_pins_poly : ComputableInPolyTime (fun p : Nat×List Nat=>validPins p.1 p.2) (encPair U Us) encBool := by
  let p := fst (encPair U Us) U
  let i := snd (encPair U Us) U
  exact allWithInput (test:=fun (p : Nat×List Nat) i=>decide (i<p.1)) (snd U Us) (unary_lt' i p.fst')

attribute [local irreducible] coordinateRow in
theorem zero_system_poly : ComputableInPolyTime (fun p : PinInput=>pinSystem p.1 p.2.1 p.2.2 (fun _=>0)) PI Rs := by
  let p := fst PI U
  let i := snd PI U
  let row := coordinate_poly.comp (p.fst'.prod (i.prod (const (0:Int))))
  let rows := mapWithInput (f:=fun (p : PinInput) i=>coordinateRow p.1 i 0)
    (snd U (encPair Rs Us)).snd' row
  exact listAppend' rows (snd U (encPair Rs Us)).fst'

attribute [local irreducible] coordinateRow in
theorem unit_system_poly : ComputableInPolyTime (fun p : PinInput×Nat=>pinSystem p.1.1 p.1.2.1 p.1.2.2 (oneAt p.2)) (encPair PI U) Rs := by
  let p := fst (encPair PI U) U
  let j := snd (encPair PI U) U
  let i := p.snd'
  let b := (beq j i).ite (const (encOut:=I) (1:Int)) (const (0:Int))
  let bit : ComputableInPolyTime (fun p : (PinInput×Nat)×Nat=>oneAt p.1.2 p.2) (encPair (encPair PI U) U) I :=
    b.of_enc_eq (fun p=>by simp [oneAt])
  let row := coordinate_poly.comp (p.fst'.fst'.prod (j.prod bit))
  let src := fst PI U
  let rows := mapWithInput (f:=fun (p : PinInput×Nat) j=>coordinateRow p.1.1 j (oneAt p.2 j))
    src.snd'.snd' row
  exact listAppend' rows src.snd'.fst'

attribute [local irreducible] homogeneous pinSystem divisor in
theorem shared_divisor_poly : ComputableInPolyTime (fun p : PinInput=>sharedDivisor p.1 p.2.1 p.2.2) PI I := by
  let n := fst U (encPair Rs Us)
  let x := snd U (encPair Rs Us)
  let src := n.prod ((homogeneous_poly.comp x.fst').prod x.snd')
  exact divisor_poly.comp (n.prod (zero_system_poly.comp src))

abbrev PD := encPair PI I

attribute [local irreducible] homogeneous pinSystem withDivisor in
theorem unit_query_poly : ComputableInPolyTime (fun p : (PinInput×Int)×Nat=>unitQuery p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair PD U) encBool := by
  let a := fst PD U
  let p := a.fst'
  let x := p.snd'
  let i := snd PD U
  let src := (p.fst'.prod ((homogeneous_poly.comp x.fst').prod x.snd')).prod i
  exact with_divisor_poly.comp (p.fst'.prod (a.snd'.prod (unit_system_poly.comp src)))

attribute [local irreducible] sharedDivisor unitQuery validPins in
theorem direction_test_poly : ComputableInPolyTime (fun p : PinInput=>directionTest p.1 p.2.1 p.2.2) PI encBool := by
  let base := fst PI I
  let all := allWithInput (test:=fun (p : PinInput×Int) i=>unitQuery p.1.1 p.1.2.1 p.1.2.2 p.2 i)
    base.snd'.snd' unit_query_poly
  let valid := valid_pins_poly.comp (base.fst'.prod base.snd'.snd')
  exact (bool_and' valid all).comp ((id' (encIn:=PI)).prod shared_divisor_poly)

attribute [local irreducible] integerSolve directionTest in
theorem cube_test_poly : ComputableInPolyTime (fun p : PinInput=>cubeTest p.1 p.2.1 p.2.2) PI encBool :=
  bool_and' (integer_solve_poly.comp ((fst U (encPair Rs Us)).prod (snd U (encPair Rs Us)).fst')) direction_test_poly

#print axioms homogeneous_poly
#print axioms zero_system_poly
#print axioms unit_system_poly
#print axioms shared_divisor_poly
#print axioms unit_query_poly
#print axioms direction_test_poly
#print axioms cube_test_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

