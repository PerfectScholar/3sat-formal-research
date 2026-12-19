import ResidualHornSharedProductFactored
import ResidualAffineCoverPairClosureNative
import ResidualAffineDisjointCoverNative
import ResidualHornSharedProductCoordinateLiftNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineCoverLeaf (Query)
open AffineClauseVolume (deny deny_poly)
open SharedJoinHardness (Frames encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 2700000
attribute [local irreducible] ComputableInPolyTime

private abbrev H := encFrames
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev HQ := encPair H Q
private abbrev B := encBool
private abbrev O := encOption B
private abbrev KG := encPair (encList encNat) G

theorem source_poly : ComputableInPolyTime source H Q :=
  (snd C G).prod ((map deny_poly).comp (fst C G))

theorem read_back_poly : ComputableInPolyTime (fun z : Frames × Query => readBack z.1 z.2) HQ H := by
  let keep := contains (fst HQ R).snd'.snd' (deny_poly.comp (snd HQ R))
  let clauses := filterWithInput (test := fun (z : Frames × Query) r => z.2.2.contains (deny r))
    (fst H Q).fst' keep
  exact clauses.prod (snd H Q).fst'

theorem reduce_poly : ComputableInPolyTime reduce H H :=
  read_back_poly.comp (id'.prod (AffineCoverPairClosure.close_poly.comp source_poly))

theorem kernel_poly : ComputableInPolyTime makeKernel H KG :=
  Coordinates.kernel_poly.comp reduce_poly

theorem finish_poly : ComputableInPolyTime finish H O := by
  let consistent := XORSAT.computableInPolyTime_solve.comp (snd C G)
  let empty := (listIsEmpty' R).comp (fst C G)
  exact consistent.ite (empty.ite (const (some true)) Coordinates.try_kernel_poly) (const (some false))

theorem attempt_poly : ComputableInPolyTime attempt H O := finish_poly.comp reduce_poly

theorem solve_poly : ComputableInPolyTime solve H O :=
  (optionElimWithInput (body := fun (_ : Frames) b => some b)
    attempt_poly Coordinates.solve_poly ((optionSome B).comp (snd H B))).of_enc_eq
    (fun p => by cases h : attempt p <;> simp [solve,h])

theorem P_eq_NP_of_factored_kernel_solver (d : Coordinates.Kernel → Bool)
    (time : ComputableInPolyTime d KG B)
    (correct : ∀ k, d k = true ↔ Coordinates.RealModel k)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  AliasQuotient.P_eq_NP_of_separated_core_solver (d ∘ makeKernel) (time.comp kernel_poly)
    (fun _ thin _ _ => (correct _).trans (kernel_exact thin)) enc

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored
