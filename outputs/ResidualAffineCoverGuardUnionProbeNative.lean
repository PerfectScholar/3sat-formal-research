import ResidualAffineCoverGuardUnionProbe
import ResidualAffineCoverLeafNative
import ResidualAffinePhaseMaskQuartetNative
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query strip)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (sums_poly)

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev B := encBool
private abbrev P := encPair G G
private abbrev U := encPair G P
private abbrev D := encList G
private abbrev Q := encPair G D

theorem readyUnion_poly : ComputableInPolyTime readyUnion U B := by
  let b := fst G P
  let p := snd G P
  let c := p.fst'
  let d := p.snd'
  let cLive := XORSAT.computableInPolyTime_solve.comp (listAppend' c b)
  let dLive := XORSAT.computableInPolyTime_solve.comp (listAppend' d b)
  let cCount := (length_list E).comp (AffineRelativeBasis.select_poly.comp (b.prod c))
  let dCount := (length_list E).comp (AffineRelativeBasis.select_poly.comp (b.prod d))
  let cTwo := beq cCount (const (encOut := encUnary) 2)
  let dTwo := beq dCount (const (encOut := encUnary) 2)
  let apart := bool_not.comp
    (XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' c d) b))
  exact bool_and' (bool_and' (bool_and' (bool_and' cLive dLive) cTwo) dTwo) apart

theorem candidateRows_poly : ComputableInPolyTime candidateRows U G :=
  (sums_poly 2).comp (AffineRelativeBasis.select_poly.comp ((fst G P).prod (snd G P).fst'))

theorem acceptsRow_poly :
    ComputableInPolyTime (fun p : UnionInput × Eqn => acceptsRow p.1 p.2) (encPair U E) B := by
  let p := fst U E
  let e := snd U E
  let baseImplies := AffineWidthTwo.implies_poly.comp (p.fst'.prod e)
  let rightImplies := AffineWidthTwo.implies_poly.comp ((listAppend' p.snd'.snd' p.fst').prod e)
  exact bool_and' (bool_not.comp baseImplies) rightImplies

theorem findUnion_poly : ComputableInPolyTime findUnion U (encOption E) :=
  readyUnion_poly.ite (findWithInput (test := acceptsRow) candidateRows_poly acceptsRow_poly) (const none)

theorem fusePair_poly :
    ComputableInPolyTime (fun p : Query × (Equations × Equations) => fusePair p.1 p.2)
      (encPair Q P) Q := by
  let selected := findUnion_poly.comp ((fst Q P).fst'.prod (snd Q P))
  let old := (fst (encPair Q P) E).fst'
  let pair := (fst (encPair Q P) E).snd'
  let e := snd (encPair Q P) E
  let newBoard := listAppend' old.fst' (cons' (AffineWidthTwo.negate_poly.comp e) (const []))
  let removeC := AffineCoverLeaf.strip_poly.comp (old.snd'.prod pair.fst')
  let removeBoth := AffineCoverLeaf.strip_poly.comp (removeC.prod pair.snd')
  exact optionElimWithInput (body := fun (p : Query × (Equations × Equations)) (r : Eqn) =>
    (p.1.1 ++ [AffineWidthTwo.negate r],strip (strip p.1.2 p.2.1) p.2.2))
    selected (fst Q P) (newBoard.prod removeBoth)

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

