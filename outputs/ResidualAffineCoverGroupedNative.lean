import ResidualAffineCoverGroupedSolve
import ResidualAffineCoverGuardScopePairSharedNative
import ResidualAffinePhaseMaskQuartetNative

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (sums_poly)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift_poly)

set_option maxRecDepth 14000
set_option maxHeartbeats 4900000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev U := encPair Q E
private abbrev M := encPair G G
private abbrev B := encBool
private abbrev O := encOption G
private abbrev Answer := encOption B

theorem basis_poly :
    ComputableInPolyTime (fun p : Equations × Equations => basis p.1 p.2) M O := by
  let live := XORSAT.computableInPolyTime_solve.comp (listAppend' (snd G G) (fst G G))
  let small := beq (length_list E) (const (encOut := encUnary) 2)
  let inspect := small.ite (optionSome G) (const none)
  exact live.ite (inspect.comp AffineRelativeBasis.select_poly) (const none)

theorem prepare_poly : ComputableInPolyTime prepare Q Q := by
  have list : ComputableInPolyTime (Option.toList : Option Equations → List Equations) O D := by
    let unwrap := optionElimWithInput (body := fun (_ : Option Equations) d => [d])
      (id' (encIn := O)) (const []) (cons' (snd O G) (const []))
    exact unwrap.of_enc_eq (fun a => by cases a <;> rfl)
  let inspect := basis_poly.comp ((fst Q G).fst'.prod (snd Q G))
  let packed := flatMapWithInput (f := fun (q : Query) d => (basis q.1 d).toList)
    (snd G D) (list.comp inspect)
  exact (fst G D).prod packed

theorem side_poly : ComputableInPolyTime (fun p : Equations × Eqn => side p.1 p.2) (encPair G E) G :=
  cons' (snd G E) (fst G E)

theorem enclosedRows_poly :
    ComputableInPolyTime (fun p : Query × Eqn => enclosedRows p.1 p.2) U D := by
  let ctx := fst U G
  let d := snd U G
  let source := listAppend' d ctx.fst'.fst'
  let implies := AffineWidthTwo.implies_poly.comp (source.prod ctx.snd')
  exact filterWithInput (test := fun (p : Query × Eqn) d => AffineWidthTwo.implies (d ++ p.1.1,p.2))
    (fst Q E).snd' implies

theorem restrictions_poly :
    ComputableInPolyTime (fun p : Query × Eqn => restrictions p.1 p.2) U G := by
  let ctx := fst U G
  let d := snd U G
  let half := side_poly.comp (ctx.fst'.fst'.prod ctx.snd')
  let avoid := AffineCoverEnvelope.blockNeg_poly.comp (half.prod d)
  exact flatMapWithInput (f := fun (p : Query × Eqn) d => AffineCoverEnvelope.blockNeg (side p.1.1 p.2) d)
    enclosedRows_poly avoid

theorem kills_poly : ComputableInPolyTime (fun p : Query × Eqn => kills p.1 p.2) U B := by
  let base := (fst Q E).fst'
  let e := snd Q E
  let half := side_poly.comp (base.prod e)
  let live := XORSAT.computableInPolyTime_solve.comp half
  let proper := bool_not.comp (AffineWidthTwo.implies_poly.comp (base.prod e))
  let impossible := bool_not.comp
    (XORSAT.computableInPolyTime_solve.comp (listAppend' restrictions_poly half))
  exact bool_and' (bool_and' live proper) impossible

theorem candidates_poly : ComputableInPolyTime candidates Q G := by
  let items := flatMapWithInput (encB := E) (f := fun (_ : Query) (d : Equations) =>
    AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank.sums (d.take 2))
    (snd G D) ((sums_poly 2).comp (snd Q G))
  exact (AutarkyProfile.dedup_poly E).comp items

theorem equations_poly : ComputableInPolyTime equations Q G := by
  let justified := filterWithInput (test := kills) candidates_poly kills_poly
  exact ((map AffineWidthTwo.negate_poly).comp justified).comp prepare_poly

theorem tighten_poly : ComputableInPolyTime tighten Q Q :=
  (listAppend' (fst G D) equations_poly).prod (snd G D)

theorem run_poly : ComputableInPolyTime run Q Answer := by
  let done := (listIsEmpty' G).comp (snd G D)
  let decision := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G D))
  let branch := done.ite decision (AffineCoverPairClosure.run_poly.comp tighten_poly)
  exact branch.comp AffineCoverPairClosure.close_poly

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF Answer :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (run_poly.comp (AffineCoverGuard.Restriction.ScopePair.Shared.compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverGrouped

