import ResidualOppositeBinarySeparatedMixedOffer

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice_poly)
open AffineRows (encSystem)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev Q := encQuery

theorem unaryImpossible_poly (a : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => unaryImpossible p.1 p.2 a) (encPair Q N) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    ((fst G C).comp (settle_poly.comp (augment_poly.comp (slice_poly a)))))

theorem bothPinsRefuted_poly :
    ComputableInPolyTime (fun p : Query × Nat => bothPinsRefuted p.1 p.2) (encPair Q N) B :=
  bool_and' (unaryImpossible_poly false) (unaryImpossible_poly true)

theorem mixedScan_poly : ComputableInPolyTime mixedScan Q B := by
  let bank := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact anyWithInput (test := bothPinsRefuted) bank bothPinsRefuted_poly

theorem exteriorReject_poly : ComputableInPolyTime exteriorReject C (encOption B) :=
  (mixedScan_poly.comp exteriorOnly_poly).ite (const (some false)) (const none)

theorem single_refutation_keeps_mixed_open :
    unaryImpossible (exteriorOnly [[(0,true)]]) 5 false = true ∧
    unaryImpossible (exteriorOnly [[(0,true)]]) 5 true = false ∧
    exteriorReject [[(0,true)]] = none := by
  decide +kernel

theorem paired_refutations_reject :
    exteriorReject [[(0,true)],[(0,false)]] = some false := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Separated

