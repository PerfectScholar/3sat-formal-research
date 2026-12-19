import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachAlign
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (encVector encTallyRow)
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev U := encUnary
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Cs := encColumns
private abbrev Ps := encPoints
private abbrev A := encPair Ns (encPair V V)

theorem coeff_poly : ComputableInPolyTime (fun q : Vector×Nat=>coeffAt q.1 q.2) (encPair V N) I :=
  Bundle.Pair.coefficient_poly.comp (((fst V N).prod (const (encOut:=Is) [])).prod (snd V N))

theorem columns_poly : ComputableInPolyTime (fun q : List Nat×Vector×Vector=>columns q.1 q.2.1 q.2.2) A Cs := by
  let src := fst A N
  let x := snd A N
  let first := coeff_poly.comp (src.snd'.fst'.prod x)
  let second := coeff_poly.comp (src.snd'.snd'.prod x)
  exact mapWithInput (f:=fun (q : List Nat×Vector×Vector) x=>(x,coeffAt q.2.1 x,coeffAt q.2.2 x))
    (fst Ns (encPair V V)) (x.prod (first.prod second))

theorem align_poly : ComputableInPolyTime (fun q : Vector×Vector=>align q.1 q.2) (encPair V V) Cs := by
  let a := TallyProject.names_poly.comp (fst V V)
  let b := TallyProject.names_poly.comp (snd V V)
  let names := (AutarkyProfile.dedup_poly N).comp (listAppend' a b)
  exact columns_poly.comp (names.prod id')

theorem aligned_reach_poly : ComputableInPolyTime (fun q : Nat×Vector×Vector=>reach q.1 (align q.2.1 q.2.2))
    (encPair U (encPair V V)) Ps :=
  reach_poly.comp ((fst U (encPair V V)).prod (align_poly.comp (snd U (encPair V V))))

#print axioms coeff_poly
#print axioms align_poly
#print axioms aligned_reach_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach
