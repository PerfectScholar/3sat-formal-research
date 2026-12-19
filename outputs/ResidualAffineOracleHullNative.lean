import ResidualAffineOracleHull
import ResidualHornSharedAffineNative

namespace CanonicalResidual.PhaseJoin.AffineOracleHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineObservationRank.HornMinimumSamples.SharedAffine (recover_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins adjoin adjoin_poly seed_poly seed_board seed_length)

set_option maxHeartbeats 4000000
set_option maxRecDepth 21500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev R := BatchBinary.encRow

section
variable {X : Type} (encX : X ↪ List Bool) {ask : X → Oracle}
variable (query : ComputableInPolyTime (fun p : (X × Equations) × Pins => ask p.1.1 p.1.2 p.2)
  (encPair (encPair encX G) R) B)

local notation "I" => encPair encX K
local notation "F" => encPair I G

private theorem violation_poly :
    ComputableInPolyTime (fun e : Eqn => [AffineWidthTwo.negate e]) E G :=
  cons' AffineWidthTwo.negate_poly (const [])

include query

private theorem escape_poly :
    ComputableInPolyTime (fun p : (X × List Nat) × Equations => escape (ask p.1.1) p.2) F (encOption E) := by
  let env := fst F E
  let extra := violation_poly.comp (snd F E)
  let flag := query.comp ((env.fst'.fst'.prod extra).prod (const (encOut := R) []))
  exact findWithInput (test := fun (p : (X × List Nat) × Equations) e =>
    ask p.1.1 [AffineWidthTwo.negate e] []) (snd I G) flag

private theorem point_poly :
    ComputableInPolyTime (fun p : (X × List Nat) × Eqn => point (ask p.1.1) p.1.2 p.2)
      (encPair I E) R := by
  let env := fst I E
  let extra := violation_poly.comp (snd I E)
  exact (recover_poly (encPair encX G) (test := fun p ps => ask p.1 p.2 ps) query).comp ((env.fst'.prod extra).prod env.snd')

private theorem advance_poly :
    ComputableInPolyTime (fun p : (X × List Nat) × Equations => advance (ask p.1.1) p.1.2 p.2) F G := by
  let env := fst F E
  let e := snd F E
  let newPoint := (point_poly encX query).comp (env.fst'.prod e)
  let patch := adjoin_poly.comp ((env.fst'.snd'.prod env.snd').prod (newPoint.prod e))
  exact (optionElimWithInput (body := fun (p : (X × List Nat) × Equations) e =>
    adjoin ((p.1.2,p.2),(point (ask p.1.1) p.1.2 e,e))) (escape_poly encX query) (snd I G) patch).of_enc_eq
    (fun p => by cases h : escape (ask p.1.1) p.2 <;> simp [advance,Option.elim,h])

private theorem grow_poly :
    ComputableInPolyTime (fun p : (X × List Nat) × Pins => grow (ask p.1.1) p.1.2 p.2)
      (encPair I R) G := by
  let scope := (fst I R).snd'
  let init := seed_poly.comp (scope.prod (snd I R))
  let count := (length_list N).comp scope
  have num : PolyBounded (fun p : (X × List Nat) × Pins => (encPair I R p).length)
      (fun p => p.1.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using count.polyBounded_length
  let size := num.mul (((PolyBounded.const 4).mul scope.polyBounded_length).add (.const 5))
  apply iterateWith (par := Prod.fst) (step := fun p => advance (ask p.1) p.2)
    (fst I R) count init (advance_poly encX query) size
  intro p k _
  have bounded := iterate_bounds (ask p.1.1) p.1.2 k _ (seed_board (p.1.2,p.2))
  exact (AffineRows.board_size bounded.1).trans
    (Nat.mul_le_mul_right _ (by simpa only [seed_length] using bounded.2))

theorem hull_poly : ComputableInPolyTime (fun p : X × List Nat => hull (ask p.1) p.2) I G := by
  let context := (fst encX K).prod (const (encOut := G) [])
  let first := (recover_poly (encPair encX G) (test := fun p ps => ask p.1 p.2 ps) query).comp (context.prod (snd encX K))
  let live := query.comp (context.prod (const (encOut := R) []))
  exact live.ite ((grow_poly encX query).comp ((id' (encIn := I)).prod first)) (const impossible)

end

end CanonicalResidual.PhaseJoin.AffineOracleHull
