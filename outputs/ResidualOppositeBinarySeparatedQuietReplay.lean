import ResidualOppositeBinarySeparatedPairedFramesNative

/-! Reduce a complete exterior replay to the first fixed round when it adds
no parity, and stop each internal affine propagation at its first fixed state. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open Feedback (Target Pending catalogue offer queryWith)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

theorem completeExterior_initial_iff (q : Query) :
    completeExterior q = some (catalogue q.2) ↔ exteriorOpen q = true ∧
      ∀ t ∈ catalogue q.2, offer (q,t) = false := by
  constructor
  · intro hit
    obtain ⟨fixed,gate⟩ := completed_exterior_fixed hit
    rw [Feedback.initial_exact] at gate
    have same : Feedback.step q (catalogue q.2) = catalogue q.2 := by
      rw [fixed,Feedback.close_fixed]
    unfold Feedback.step at same
    rw [Feedback.initial_exact,List.filter_eq_self] at same
    exact ⟨gate,fun t used => by simpa only [Bool.not_eq_true'] using same t used⟩
  · rintro ⟨gate,all⟩
    have same : Feedback.step q (catalogue q.2) = catalogue q.2 := by
      unfold Feedback.step
      rw [Feedback.initial_exact]
      exact List.filter_eq_self.mpr fun t used => by simpa only [Bool.not_eq_true'] using all t used
    have fixed : advanceExterior q (some (catalogue q.2)) = some (catalogue q.2) := by
      simp only [advanceExterior_some,Feedback.initial_exact,gate,ite_true,same]
    unfold completeExterior
    exact Function.iterate_fixed fixed _

def rankUntilFixed : Nat → Query → Query
  | 0,q => q
  | n+1,q =>
      let r := RankOneClosure.step q
      if r.2.length == q.2.length then q else rankUntilFixed n r

theorem rankUntilFixed_exact (n : Nat) (q : Query) :
    rankUntilFixed n q = (RankOneClosure.step)^[n] q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      rw [rankUntilFixed,Function.iterate_succ_apply]
      split
      · rename_i test
        have equal : (RankOneClosure.step q).2.length = q.2.length := beq_iff_eq.mp test
        have fixed : RankOneClosure.step q = q := by
          by_contra moved
          exact (Nat.ne_of_lt (RankOneClosure.step_decreases moved)) equal
        rw [fixed,Function.iterate_fixed fixed]
      · exact ih _

def settleUntilFixed (q : Query) : Query :=
  let first := rankUntilFixed q.2.length q
  let middle := Implication.strengthen (MinimumClause.normalize first)
  rankUntilFixed middle.2.length middle

theorem settleUntilFixed_exact (q : Query) : settleUntilFixed q = settle q := by
  simp only [settleUntilFixed,rankUntilFixed_exact,settle,RankOneClosure.close]

def replayPhase (q : Query) (uv : Edge) (a c : Bool) : Bool :=
  !XORSAT.solve (settleUntilFixed (pairSlice q uv a c)).1

theorem replayPhase_exact (q : Query) (uv : Edge) (a c : Bool) :
    replayPhase q uv a c = phaseImpossible q uv a c := by
  rw [replayPhase,settleUntilFixed_exact,phaseImpossible]

def replayOffer (q : Query) (t : Target) : Bool :=
  if Feedback.known (q.1,t) then true else
    let uv := t.1
    if t.2 then
      if replayPhase q uv false false then replayPhase q uv true true else false
    else
      if replayPhase q uv false true then replayPhase q uv true false else false

theorem replayOffer_exact (q : Query) (t : Target) : replayOffer q t = offer (q,t) := by
  simp only [replayOffer,offer,Feedback.excluded,replayPhase_exact]
  split
  · rfl
  · cases t.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      (first | cases phaseImpossible q t.1 false false <;> rfl |
        cases phaseImpossible q t.1 false true <;> rfl)

def replayUnary (q : Query) (v : Nat) (b : Bool) : Bool :=
  !XORSAT.solve (settleUntilFixed (augment (slice q v b))).1

theorem replayUnary_exact (q : Query) (v : Nat) (b : Bool) :
    replayUnary q v b = unaryImpossible q v b := by
  rw [replayUnary,settleUntilFixed_exact,unaryImpossible]

def replayGate (q : Query) : Bool :=
  XORSAT.solve (settleUntilFixed (augment q)).1 &&
    !(q.2.distinctVars.any fun v => if replayUnary q v false then replayUnary q v true else false)

theorem replayGate_exact (q : Query) : replayGate q = exteriorOpen q := by
  rw [replayGate,settleUntilFixed_exact,exteriorOpen,mixedScan]
  have same : (q.2.distinctVars.any fun v => if replayUnary q v false then replayUnary q v true else false) =
      q.2.distinctVars.any (bothPinsRefuted q) := by
    apply List.any_congr rfl
    intro v
    rw [replayUnary_exact,replayUnary_exact,bothPinsRefuted]
    cases unaryImpossible q v false <;> rfl
  rw [same]

def replayQuiet (q : Query) : Bool :=
  replayGate q && (catalogue q.2).all fun t => !replayOffer q t

theorem replayQuiet_exact (q : Query) :
    replayQuiet q = true ↔ completeExterior q = some (catalogue q.2) := by
  rw [replayQuiet,replayGate_exact,Bool.and_eq_true,List.all_eq_true,completeExterior_initial_iff]
  simp only [replayOffer_exact,Bool.not_eq_true']

end CanonicalResidual.OppositeBinaryBalance.Separated
