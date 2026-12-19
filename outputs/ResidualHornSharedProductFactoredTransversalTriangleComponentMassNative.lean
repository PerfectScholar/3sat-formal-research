import ResidualHornSharedProductFactoredTransversalTriangleComponentMass
import ResidualHornSharedProductFactoredTransversalTriangleConditionalMassNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState scopes_poly local_state_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair G R
private abbrev O := encOption N
private abbrev Os := encList O
abbrev encRatio := encPair N N
private abbrev Answer := encOption encRatio

theorem forced_true_poly : ComputableInPolyTime (fun p : AffineRows.Equations × Clause Nat =>
    isForcedTrue p.1 p.2) P encBool := by
  exact anyWithInput (snd G R) (AffineWidthTwo.implies_poly.comp
    ((fst P L).fst'.prod (AffineClauseLearning.pin_poly.comp (snd P L))))

theorem shorten_poly : ComputableInPolyTime shorten encQuery C := by
  let input := (fst encQuery R).fst'.prod (snd encQuery R)
  let retained := filterWithInput (test := fun (q : Query) r => !isForcedTrue q.1 r)
    (snd G C) (bool_not.comp (forced_true_poly.comp input))
  exact mapWithInput (f := fun (q : Query) r => AffineCollectiveFusion.active (q.1,r))
    retained (AffineCollectiveFusion.active_poly.comp input)

theorem prepared_poly : ComputableInPolyTime prepared encQuery encQuery :=
  (fst G C).prod shorten_poly

theorem replies_poly : ComputableInPolyTime replies encQuery Os :=
  mapWithInput (f := fun q ns => ConditionalMass.survival (localState q ns)) scopes_poly
    (ConditionalMass.survival_poly.comp local_state_poly)

theorem combine_poly : ComputableInPolyTime combine Os Answer := by
  let all := allWithInput (test := fun (_ : List (Option Nat)) v => v.isSome)
    (id' (encIn := Os)) (optionIsSome (snd Os O))
  let values := ComputableInPolyTime.map (optionGetDWithInput (id' (encIn := O)) (const 0))
  let numer := binary_prod.comp values
  let denom := binary_two_pow.comp (unary_mul' (const (encOut := encUnary) 6) (length_list O))
  exact all.ite ((optionSome encRatio).comp (numer.prod denom)) (const none)

attribute [local irreducible] XORSAT.solve AffineClauseVolume.fits replies combine in
theorem quotient_poly : ComputableInPolyTime quotient encQuery Answer :=
  (XORSAT.computableInPolyTime_solve.comp (fst G C)).ite
    ((contains (snd G C) (const (encOut := R) [])).ite (const (some (0,1)))
      (AffineClauseVolume.fits_poly.ite (combine_poly.comp replies_poly) (const none))) (const none)

theorem survival_poly : ComputableInPolyTime survival encQuery Answer :=
  quotient_poly.comp prepared_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
