import ResidualLinearPacketSyndromeWedgeCoverFour

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2600000
set_option maxRecDepth 12300
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev W := encPair N (encPair N N)
private abbrev Ws := encList W
private abbrev G := XORSAT.encoding
private abbrev Q := encPair encBoard Ws
private abbrev T := encPair G Q
private abbrev A := encPair G (encPair W W)
private abbrev V := encPair G Ws
private abbrev O := encOption B

private theorem ban_poly : ComputableInPolyTime ban W G := by
  let x := fst N (encPair N N)
  let rest := snd N (encPair N N)
  let row (i : Wedge → Nat) (h : ComputableInPolyTime i W N) :=
    encAffineEquation_mk_polyTime N (cons' x (cons' h (const []))) (const false)
  exact cons' (row _ rest.fst') (cons' (row _ rest.snd') (const []))

theorem pairProbe_poly : ComputableInPolyTime pairProbe A B := by
  let ws := snd G (encPair W W)
  let w := ban_poly.comp ws.fst'
  let v := ban_poly.comp ws.snd'
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' w v) (fst G (encPair W W)))

private theorem probeAt_poly (i j : Nat) : ComputableInPolyTime (fun p => probeAt p i j) V B := by
  have atIndex (n : Nat) : ComputableInPolyTime (fun p : XORSAT.System × List Wedge =>
      p.2.getD n (0,0,0)) V W :=
    (listGetDWithInput (snd G Ws) (const n) (0,0,0)).of_enc_eq
      (fun p => congrArg W (List.getD_eq_getElem?_getD (l := p.2)).symm)
  exact pairProbe_poly.comp ((fst G Ws).prod ((atIndex i).prod (atIndex j)))

theorem overlaps_poly : ComputableInPolyTime overlaps V B :=
  bool_or' (bool_or' (bool_or' (bool_or' (bool_or'
    (probeAt_poly 0 1) (probeAt_poly 0 2)) (probeAt_poly 0 3)) (probeAt_poly 1 2))
      (probeAt_poly 1 3)) (probeAt_poly 2 3)

theorem judge_poly : ComputableInPolyTime judge T O := by
  let ws := (snd G Q).snd'
  let cnt := (length_list W).comp ws
  let four := const (encIn := T) (encOut := encUnary) 4
  let report := (optionSome B).comp (overlaps_poly.comp (active_poly.prod ws))
  apply ((XORSAT.computableInPolyTime_solve.comp active_poly).ite'
    ((unary_lt' cnt four).ite' (const (some true))
      ((decide_eq' cnt four).ite' report (const none))) (const (some false))).of_enc_eq
  intro s
  simp [judge]

theorem fastClose_poly : ComputableInPolyTime fastClose T T :=
  close_poly.of_enc_eq (fun s => by simp only [fastClose_eq])

theorem solve_poly : ComputableInPolyTime solve T O := judge_poly.comp fastClose_poly

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_poly.comp (fromPositive_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.CoverFour
