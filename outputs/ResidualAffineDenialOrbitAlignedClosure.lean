import ResidualAffineDenialOrbitAlignedNative
import ResidualAffineCoverSlackClosureNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineCoverLeaf (Query SAT)
open AffineCoverSlackHull

set_option maxRecDepth 14500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev B := encBool
private abbrev O := encOption B

def learned (q : Query) : Query := (Closure.finishBoard q,q.2)

theorem learned_exact (q : Query) : SAT (learned q) ↔ SAT q := by
  apply exists_congr
  intro a
  unfold learned Closure.finishBoard
  rw [(Closure.loop_valid q _).2]
  exact Closure.rounds_exact q _ a

def batchVerdict (q : Query) : Option Bool :=
  let compact := reducedFast q
  if compact.2.length < q.2.length then AffineDenialOrbit.run compact else none

theorem batchVerdict_exact {q : Query} {b : Bool} (hit : batchVerdict q = some b) :
    b = true ↔ SAT q := by
  unfold batchVerdict at hit
  dsimp only at hit
  split at hit
  · exact (AffineDenialOrbit.run_exact hit).trans (by simpa only [reducedFast_eq] using reduced_exact q)
  · contradiction

def onLearned (q : Query) : Option Bool :=
  (Closure.solveReduced q).orElse fun _ => batchVerdict q

def afterClosure (q : Query) : Option Bool :=
  (batchVerdict q).orElse fun _ => onLearned (learned q)

theorem afterClosure_retains {q : Query} {b : Bool} (old : Closure.run q = some b) :
    afterClosure q = some b := by
  cases early : batchVerdict q with
  | none =>
    change Closure.solveReduced (learned q) = some b at old
    simp only [afterClosure,onLearned,early,old,Option.orElse_none,Option.orElse_some]
  | some v =>
    have same : v = b :=
      Bool.eq_iff_iff.mpr ((batchVerdict_exact early).trans (Closure.run_exact old).symm)
    simp only [afterClosure,early,Option.orElse_some,same]

theorem afterClosure_exact {q : Query} {b : Bool} (hit : afterClosure q = some b) :
    b = true ↔ SAT q := by
  cases early : batchVerdict q with
  | some v =>
    exact batchVerdict_exact (early.trans (by simpa only [afterClosure,early,Option.orElse_some] using hit))
  | none =>
    have late : onLearned (learned q) = some b := by
      simpa only [afterClosure,early,Option.orElse_none] using hit
    cases old : Closure.run q with
    | none =>
      change Closure.solveReduced (learned q) = none at old
      exact (batchVerdict_exact (by simpa only [onLearned,old,Option.orElse_none] using late)).trans
        (learned_exact q)
    | some answer =>
      have prior := afterClosure_retains old
      have same := Option.some.inj (prior.symm.trans hit)
      exact Closure.run_exact (old.trans (congrArg some same))

private theorem learned_poly : ComputableInPolyTime learned Q Q :=
  Closure.finishBoard_poly.prod (snd G D)

private theorem solveReduced_poly : ComputableInPolyTime Closure.solveReduced Q O := by
  let action := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineCoverMultiplicity.run_poly AffineCoverPhaseBudget.run_poly ((optionSome B).comp (snd Q B))
  exact action.of_enc_eq fun q => by
    unfold Closure.solveReduced
    cases AffineCoverMultiplicity.run q <;> rfl

attribute [local irreducible] reducedFast AffineDenialOrbit.run in
theorem batchVerdict_poly : ComputableInPolyTime batchVerdict Q O := by
  let count := (length_list G).comp (snd G D)
  let short := unary_lt' (count.comp (snd Q Q)) (count.comp (fst Q Q))
  let decideSmall := AffineDenialOrbit.run_poly.comp (snd Q Q)
  exact ((short.ite decideSmall (const none)).comp (id'.prod reducedFast_poly)).of_enc_eq
    (fun q => by simp only [batchVerdict,Function.comp_apply,decide_eq_true_eq])

private theorem onLearned_poly : ComputableInPolyTime onLearned Q O := by
  let action := optionElimWithInput (body := fun (_ : Query) b => some b)
    solveReduced_poly batchVerdict_poly ((optionSome B).comp (snd Q B))
  exact action.of_enc_eq (fun q => by unfold onLearned; cases Closure.solveReduced q <;> rfl)

theorem afterClosure_poly : ComputableInPolyTime afterClosure Q O := by
  let action := optionElimWithInput (body := fun (_ : Query) b => some b)
    batchVerdict_poly (onLearned_poly.comp learned_poly) ((optionSome B).comp (snd Q B))
  exact action.of_enc_eq (fun q => by
    unfold afterClosure
    dsimp only [Function.comp_apply]
    cases batchVerdict q <;> rfl)

#print axioms learned_exact
#print axioms batchVerdict_exact
#print axioms afterClosure_retains
#print axioms afterClosure_exact
#print axioms batchVerdict_poly
#print axioms afterClosure_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned
