import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitCoverage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

theorem read_point_poly : ComputableInPolyTime (fun p : Point×Nat=>readPoint p.1 p.2) (encPair PB U) I := by
  let b := listGetDWithInput (fst PB U) (snd PB U) false
  exact (b.ite (const (encOut:=I) 1) (const 0)).of_enc_eq (fun p=>by simp [readPoint,PrimitiveModFour.truth])

attribute [local irreducible] readPoint coordinateRow in
theorem point_system_poly : ComputableInPolyTime (fun p : PinInput×Point=>pinSystem p.1.1 p.1.2.1 p.1.2.2 (readPoint p.2)) (encPair PI PB) Rs := by
  let q := fst (encPair PI PB) U
  let i := snd (encPair PI PB) U
  let b := read_point_poly.comp (q.snd'.prod i)
  let row := coordinate_poly.comp (q.fst'.fst'.prod (i.prod b))
  let src := fst PI PB
  let pins := mapWithInput (f:=fun (p : PinInput×Point) i=>coordinateRow p.1.1 i (readPoint p.2 i))
    src.snd'.snd' row
  exact listAppend' pins src.snd'.fst'

attribute [local irreducible] divisor pinSystem in
theorem pin_modulus_poly : ComputableInPolyTime (fun p : PinInput=>pinModulus p.1 p.2.1 p.2.2) PI N :=
  intBin_natAbs.comp (divisor_poly.comp ((fst U (encPair Rs Us)).prod zero_system_poly))

abbrev PM := encPair PI N

attribute [local irreducible] withDivisor pinSystem in
theorem point_query_poly : ComputableInPolyTime (fun p : (PinInput×Nat)×Point=>
    pointQuery p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair PM PB) encBool := by
  let q := fst PM PB
  let p := q.fst'
  let v := snd PM PB
  exact with_divisor_poly.comp (p.fst'.prod ((intBin_natCast.comp q.snd').prod (point_system_poly.comp (p.prod v))))

abbrev ChartInput := PinInput×Point×Points
abbrev CI := encPair PI (encPair PB PBS)

attribute [local irreducible] pointQuery pinModulus build in
theorem missing_point_poly : ComputableInPolyTime (fun p : ChartInput=>
    missingPoint p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) CI (encOption PB) := by
  let src := fst PI (encPair PB PBS)
  let chart := snd PI (encPair PB PBS)
  let prepared := (src.prod (pin_modulus_poly.comp src)).prod chart
  let E := encPair PM (encPair PB PBS)
  let ctx := fst PM (encPair PB PBS)
  let data := snd PM (encPair PB PBS)
  let list := safe_build_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod data)
  let test := bool_not.comp (point_query_poly.comp ((fst E PB).fst'.prod (snd E PB)))
  let scan := findWithInput (test:=fun (p : (PinInput×Nat)×Point×Points) v=>
    !(pointQuery p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 v)) list test
  apply (scan.comp prepared).of_enc_eq
  intro p
  have pos := pin_modulus_positive p.1.1 p.1.2.1 p.1.2.2
  simp [missingPoint,safeBuild,max_eq_right (Nat.succ_le_of_lt pos)]

#print axioms point_system_poly
#print axioms pin_modulus_poly
#print axioms point_query_poly
#print axioms missing_point_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

