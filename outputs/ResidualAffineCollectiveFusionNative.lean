import ResidualAffineCollectiveFusion
import ResidualAffineDenialFusionNative

namespace CanonicalResidual.PhaseJoin.AffineCollectiveFusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open AffineDenialFusion (Query encQuery pinOpp_poly pool_poly containsDenial_poly)
open AffineClauseVolume (deny_poly)
open AffineClauseLearning (pin_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encClauseInput := encPair encSystem encRow
private abbrev encTest := encPair encQuery encRow

theorem active_poly : ComputableInPolyTime active encClauseInput encRow := by
  let p := fst encClauseInput encLit
  let l := snd encClauseInput encLit
  have implied := AffineWidthTwo.implies_poly.comp (p.fst'.prod (pinOpp_poly.comp l))
  exact filterWithInput (snd encSystem encRow) (bool_not.comp implied)

theorem asEquation_poly : ComputableInPolyTime asEquation encRow encEqn := by
  let rhs := (snd encNat encBool).comp (headD (encA := encLit) (encL := encRow) (0,true))
  exact encAffineEquation_mk_polyTime encNat (map (fst encNat encBool)) rhs

private theorem small_poly : ComputableInPolyTime small encQuery encBool := by
  have row := active_poly.comp ((fst encQuery encRow).fst'.prod (snd encQuery encRow))
  have short := unary_le' ((length_list encLit).comp row) (const 1)
  exact allWithInput (snd encSystem encCNF) short

private theorem units_poly : ComputableInPolyTime units encQuery encSystem := by
  have row := active_poly.comp ((fst encQuery encRow).fst'.prod (snd encQuery encRow))
  exact mapWithInput (snd encSystem encCNF) (asEquation_poly.comp row)

theorem restricted_poly : ComputableInPolyTime restricted encTest encQuery := by
  let q := fst encQuery encRow
  let t := snd encQuery encRow
  exact (listAppend' (deny_poly.comp t) q.fst').prod q.snd'

theorem containment_poly : ComputableInPolyTime containment encTest encBool := by
  let p := fst encTest encRow
  let c := snd encTest encRow
  exact allWithInput (fst encQuery encRow).snd'
    (containsDenial_poly.comp (p.fst'.fst'.prod (c.prod p.snd')))

theorem fuses_poly : ComputableInPolyTime fuses encTest encBool := by
  let small := small_poly.comp restricted_poly
  let unitRows := units_poly.comp restricted_poly
  let base := (fst encSystem encCNF).comp restricted_poly
  let contradiction := bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' unitRows base))
  exact bool_and' (bool_and' containment_poly small) contradiction

private theorem findTarget_poly : ComputableInPolyTime findTarget encQuery (encOption encRow) :=
  findWithInput (listAppend' (snd encSystem encCNF) pool_poly) fuses_poly

private theorem clauseSAT_poly : ComputableInPolyTime clauseSAT encClauseInput encBool := by
  let p := fst encClauseInput encLit
  let l := snd encClauseInput encLit
  have machine := XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp l) p.fst')
  exact anyWithInput (snd encSystem encRow) machine

theorem decideTarget_poly : ComputableInPolyTime
    (fun p : Query × Clause Nat => clauseSAT (p.1.1,p.2)) encTest encBool :=
  clauseSAT_poly.comp ((fst encQuery encRow).fst'.prod (snd encQuery encRow))

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := by
  have machine := optionMapWithInput (f := fun (q : Query) t => clauseSAT (q.1,t)) findTarget_poly decideTarget_poly
  exact machine

end CanonicalResidual.PhaseJoin.AffineCollectiveFusion

#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.fuses_poly
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.solve_poly
