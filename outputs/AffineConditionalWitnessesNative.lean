import AffineConditionalWitnessesEncoded

/-! Uniform binary bit time for the fixed-radius entry, including guard and frame checks. -/
namespace BooleanWitnessAlgebra.Conditional.Encoded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (encEqn encSystem labels_poly)
open CanonicalResidual.PinSummary.MomentBall (selections selections_count selections_poly)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
  (equationCheck equationCheck_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev NS := encList N
private abbrev E := encEqn
private abbrev G := encSystem

abbrev encRequest := encPair G E

private theorem checkEquation_poly {α : Type} {A : α ↪ List Bool}
    {e : α → Eqn} {s : α → List Nat} (eqn : ComputableInPolyTime e A E)
    (support : ComputableInPolyTime s A NS) :
    ComputableInPolyTime (fun q => equationCheck (e q) (readSupport (s q))) A B :=
  equationCheck_poly (read := fun q v => readSupport (s q) v) eqn
    (contains (support.comp (fst A N)) (snd A N))

private theorem frame_poly : ComputableInPolyTime frame encRequest NS :=
  labels_poly.comp (cons' (snd G E) (fst G E))

private theorem pass_poly :
    ComputableInPolyTime (fun p : Request × List Nat => pass p.1 p.2)
      (encPair encRequest NS) B := by
  let input := encPair encRequest NS
  let q := fst encRequest NS
  let s := snd encRequest NS
  let tests := allWithInput (test := fun (x : Request × List Nat) g => equationCheck g (readSupport x.2))
    q.fst' (checkEquation_poly (snd input E) (fst input E).snd')
  exact bool_or' (bool_not.comp tests) (checkEquation_poly q.snd' s)

theorem inspect_poly (r : Nat) : ComputableInPolyTime (inspect r) encRequest B :=
  allWithInput (test := pass) ((selections_poly r).comp frame_poly) pass_poly

theorem candidates_count (r : Nat) (q : Request) :
    (selections r (frame q)).length = ((frame q).length + 1) ^ r :=
  selections_count r (frame q)

theorem checked_poly (cap : Nat) :
    ComputableInPolyTime (checked cap) encRequest (encOption B) := by
  let size := (length_list E).comp (fst G E)
  let admits := unary_le' size (const cap)
  let run := admits.ite ((optionSome B).comp (inspect_poly (cap + 1))) (const none)
  apply run.of_enc_eq
  intro q
  apply congrArg (encOption B)
  change checked cap q = (if decide (q.1.length ≤ cap) = true then some (inspect (cap + 1) q) else none)
  simp [checked]

end BooleanWitnessAlgebra.Conditional.Encoded
