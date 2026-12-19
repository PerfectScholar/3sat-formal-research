import ResidualAffineCoverTwoCuts
import ResidualAffineCoverGroupedSaturationNative
import ResidualAffineCoverGuardScopePairSharedNative
import ResidualAffinePhaseMaskQuartetNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (sums_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 14600
set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev S := encPair Q E
private abbrev R := encPair G E
private abbrev P := encPair R (encPair Q Q)
private abbrev V := encPair P E
private abbrev A := encPair Q G
private abbrev O := encOption encBool

theorem join_poly :
    ComputableInPolyTime (fun p : Answer × Answer => join p.1 p.2) (encPair O O) O := by
  let left := fst O O
  let right := snd O O
  let anyTrue := bool_or' (beq left (const (some true))) (beq right (const (some true)))
  let allFalse := bool_and' (beq left (const (some false))) (beq right (const (some false)))
  exact anyTrue.ite (const (some true)) (allFalse.ite (const (some false)) (const none))

theorem cut_poly :
    ComputableInPolyTime (fun p : Query × Eqn => cut p.1 p.2) S Q :=
  (cons' (snd Q E) (fst Q E).fst').prod (fst Q E).snd'

private theorem cutOther_poly :
    ComputableInPolyTime (fun p : Query × Eqn => cut p.1 (AffineWidthTwo.negate p.2)) S Q :=
  cut_poly.comp ((fst Q E).prod (AffineWidthTwo.negate_poly.comp (snd Q E)))

theorem finish_poly : ComputableInPolyTime AffineCoverPairClosure.finish Q O := by
  let cleared := (listIsEmpty' G).comp (snd G D)
  let solved := XORSAT.computableInPolyTime_solve.comp (fst G D)
  exact cleared.ite ((optionSome encBool).comp solved) (const none)

theorem ask_poly : ComputableInPolyTime ask Q O :=
  finish_poly.comp AffineCoverClosure.close_poly

theorem twoSides_poly :
    ComputableInPolyTime (fun p : Query × Eqn => twoSides p.1 p.2) S O :=
  join_poly.comp ((ask_poly.comp cut_poly).prod (ask_poly.comp cutOther_poly))

theorem stage_poly :
    ComputableInPolyTime (fun p : Query × Eqn => stage p.1 p.2) S P := by
  let saved := (fst Q E).fst'.prod (snd Q E)
  let left := AffineCoverClosure.close_poly.comp cut_poly
  let right := AffineCoverClosure.close_poly.comp cutOther_poly
  exact saved.prod (left.prod right)

theorem independent_poly :
    ComputableInPolyTime (fun p : Prefix × Eqn => independent p.1 p.2) V encBool := by
  let base := (fst P E).fst'.fst'
  let e := (fst P E).fst'.snd'
  let f := snd P E
  let otherE := AffineWidthTwo.negate_poly.comp e
  let otherF := AffineWidthTwo.negate_poly.comp f
  let upper := cons' e base
  let lower := cons' otherE base
  let first := XORSAT.computableInPolyTime_solve.comp (cons' f upper)
  let second := XORSAT.computableInPolyTime_solve.comp (cons' otherF upper)
  let third := XORSAT.computableInPolyTime_solve.comp (cons' f lower)
  let fourth := XORSAT.computableInPolyTime_solve.comp (cons' otherF lower)
  exact bool_and' (bool_and' (bool_and' first second) third) fourth

theorem after_poly : ComputableInPolyTime (fun p : Prefix × Eqn => after p.1 p.2) V O := by
  let pos := twoSides_poly.comp ((fst P E).snd'.fst'.prod (snd P E))
  let neg := twoSides_poly.comp ((fst P E).snd'.snd'.prod (snd P E))
  exact independent_poly.ite (join_poly.comp (pos.prod neg)) (const none)

theorem directions_poly : ComputableInPolyTime directions Q G := by
  let rows := snd G D
  let seen := (flatten E).comp rows
  let context := (fst Q G).fst'
  let row := snd Q G
  let relative := AffineRelativeBasis.select_poly.comp (context.prod row)
  let sum := (sums_poly 2).comp relative
  let generated := flatMapWithInput (encB := E) (f := fun (q : Query) (d : Equations) =>
    AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank.sums
      ((AffineRelativeBasis.select q.1 d).take 2)) rows sum
  exact (AutarkyProfile.dedup_poly E).comp (listAppend' seen generated)

attribute [local irreducible] after stage in
theorem firstWith_poly :
    ComputableInPolyTime (fun p : (Query × Equations) × Eqn => firstWith p.1 p.2) (encPair A E) O := by
  have packed : ComputableInPolyTime
      (fun p : (Query × Equations) × Eqn => (stage p.1.1 p.2,p.1.2))
      (encPair A E) (encPair P G) :=
    (stage_poly.comp ((fst A E).fst'.prod (snd A E))).prod (fst A E).snd'
  let ctx := fst (encPair P G) E
  let e := snd (encPair P G) E
  let test := after_poly.comp (ctx.fst'.prod e)
  have loop : ComputableInPolyTime (fun p : Prefix × Equations => p.2.findSome? (after p.1))
      (encPair P G) O :=
    findSome_poly (offer := fun (p : Prefix × Equations) e => after p.1 e) (snd P G) test
  unfold firstWith
  exact loop.comp packed

theorem scan_poly : ComputableInPolyTime scan Q O := by
  unfold scan
  exact (findSome_poly (offer := firstWith) (snd Q G) firstWith_poly).comp (id'.prod directions_poly)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts

