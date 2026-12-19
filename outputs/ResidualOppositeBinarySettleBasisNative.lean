import ResidualOppositeBinarySettleBasis

namespace CanonicalResidual.OppositeBinaryBalance.SettleBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query encQuery)
open AffineRows (encSystem encEqn)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

set_option maxRecDepth 8500
set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev Q := encQuery
private abbrev P := encPair Q G
private abbrev I := encPair Q (encPair N N)

theorem normalized_poly : ComputableInPolyTime normalized Q Q :=
  MinimumClause.normalize_poly.comp RankOneClosure.close_poly

theorem newRows_poly : ComputableInPolyTime newRows Q G :=
  AffineRelativeBasis.select_poly.comp ((fst G C).prod (Implication.learn_poly.comp (snd G C)))

theorem stage_poly : ComputableInPolyTime stage P Q :=
  (listAppend' (snd Q G) (fst Q G).fst').prod (fst Q G).snd'

theorem finish_poly : ComputableInPolyTime finish P Q := by
  let empty := (listIsEmpty' E).comp (snd Q G)
  exact empty.ite (fst Q G) (RankOneClosure.close_poly.comp stage_poly)

theorem run_poly : ComputableInPolyTime run Q Q :=
  finish_poly.comp (((id' (encIn := Q)).prod newRows_poly).comp normalized_poly)

theorem impossible_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Query × (Nat × Nat) => impossible p.1 p.2 a b) I B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    ((fst G C).comp (run_poly.comp (pairSlice_poly a b))))

end CanonicalResidual.OppositeBinaryBalance.SettleBasis
