import ResidualProbeSharedSeedPairCoverComponentBandCombinedRun
import ResidualProbeSharedSeedPairCoverComponentBandFlanksNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open Repeated (State Status)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev OB := encOption B
private abbrev StatusEnc := encOption OB
private abbrev BN := encPair N N
private abbrev R := encPair Es BN
private abbrev Rs := encList R
private abbrev Reply := encPair OB R
private abbrev Replies := encList Reply
private abbrev S := encPair StatusEnc Rs

set_option maxHeartbeats 1800000

theorem resume_poly {oracle : Flanks.Oracle} (native : ComputableInPolyTime oracle W OB) :
    ComputableInPolyTime (fun p : WeightedQuery × State => resume oracle p.1 p.2)
      (encPair W S) S := by
  let q := fst W S
  let state := snd W S
  let ready := decide_eq' state.fst' (const (encOut := StatusEnc) (some none))
  let args := q.prod state.snd'
  let replies := (Flanks.offers_poly native).comp args
  let withReplies := args.prod replies
  let retained := (map (snd OB R)).comp (snd (encPair W Rs) Replies)
  let outcome := (Repeated.mark_poly.prod retained).comp withReplies
  exact (ready.ite outcome state).of_enc_eq (fun p => by
    by_cases h : p.2.1 = some none <;> simp [resume,h,updated])

theorem advance_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × State => advance cap width p.1 p.2)
      (encPair W S) S := by
  let I := encPair W S
  let q := fst W S
  let state := snd W S
  let next := (resume_poly (ComponentBands.portfolio_poly cap width)).comp
    (q.prod (Repeated.advance_poly cap width))
  let run := optionElimWithInput (body := fun (p : WeightedQuery × State) (_ : Option Bool) => p.2)
    state.fst' next (fst I OB).snd'
  exact run.of_enc_eq (fun p => by cases h : p.2.1 <;> simp [advance,advanceWith,h])

private theorem potential_le_catalog_bits (rows : List Row) :
    potential rows ≤ 2*(Rs rows).length := by
  induction rows with
  | nil => decide +kernel
  | cons r tail ih =>
    have bitBound := square_bits_le (gap r.2)
    have gapBound : (gap r.2).size ≤ r.2.2.size := Nat.size_le_size (Nat.sub_le r.2.2 r.2.1)
    simp only [potential,length_encList,List.map_cons,List.sum_cons,length_encPair,encNat_apply,
      Nat.size_eq_bits_len] at ih ⊢
    omega

def fuel (cap : Nat) (q : WeightedQuery) : Nat :=
  Repeated.fuel cap q + Repeated.fuel cap q

theorem fuel_poly (cap : Nat) : ComputableInPolyTime (fuel cap) W U :=
  unary_add' (Repeated.fuel_poly cap) (Repeated.fuel_poly cap)

def run (cap width : Nat) (q : WeightedQuery) : State := steps cap width q (fuel cap q)

theorem run_stops (cap width : Nat) (q : WeightedQuery) : (run cap width q).1.isSome = true := by
  apply steps_stop
  have limit := potential_le_catalog_bits (Repeated.start cap q).2
  change potential (Repeated.start cap q).2 <
    ((Rs (Repeated.start cap q).2).length+1)+((Rs (Repeated.start cap q).2).length+1)
  omega

theorem run_stalls_only_without_replies {cap width : Nat} {q : WeightedQuery}
    (closed : (run cap width q).1 = some none) :
    Repeated.Stalled cap width q (run cap width q).2 ∧
      NoFlankReply (ComponentBands.portfolio cap width) q (run cap width q).2 :=
  steps_silent closed

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W S := by
  have bound := (PolyBounded.const 7).add
    ((PolyBounded.const 3).mul ((Repeated.start_poly cap).snd').polyBounded_length)
  have iterator := ComputableInPolyTime.iterateWith (step := advance cap width) (id' (encIn := W))
    (fuel_poly cap) (Repeated.start_poly cap) (advance_poly cap width) bound
    (fun q i _ => by
      change (S (steps cap width q i)).length ≤ _
      rw [length_encPair]
      change 2*(StatusEnc (steps cap width q i).1).length+1+(Rs (steps cap width q i).2).length ≤
        7+3*(Rs (Repeated.start cap q).2).length
      have status : (StatusEnc (steps cap width q i).1).length ≤ 3 :=
        Repeated.status_bits (steps cap width q i).1
      have rows : (Rs (steps cap width q i).2).length ≤ 3*(Rs (Repeated.start cap q).2).length :=
        Repeated.words_bounded (steps_refine cap width q i) (fun r member => by
          have valid := (steps_sound cap width q i).valid r member
          exact valid.lower _ valid.upper)
      omega)
  exact iterator.of_enc_eq (fun _ => rfl)

def solve (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  Repeated.finish cap q (run cap width q)

theorem solve_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (h : solve cap width q = some v) : v = true ↔ weightedWithin q :=
  Repeated.finish_exact (steps_sound cap width q (fuel cap q)) h

theorem solve_poly (cap width : Nat) : ComputableInPolyTime (solve cap width) W OB :=
  ((Repeated.finish_poly cap).comp ((id' (encIn := W)).prod (run_poly cap width))).of_enc_eq (fun _ => rfl)

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap width q).orElse fun _ => Flanks.portfolio cap width q

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (answer : portfolio cap width q = some v) : v = true ↔ weightedWithin q := by
  cases found : solve cap width q with
  | none => exact Flanks.portfolio_exact (by simpa [portfolio,found] using answer)
  | some reply =>
    have same : reply = v := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (prior : Flanks.portfolio cap width q = some v) : portfolio cap width q = some v := by
  cases found : solve cap width q with
  | none => simp [portfolio,found,prior]
  | some reply =>
    have same : reply = v := Bool.eq_iff_iff.mpr ((solve_exact found).trans (Flanks.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap width)
    (Flanks.portfolio_poly cap width) ((optionSome B).comp (snd W B))).of_enc_eq
    (fun q => by cases h : solve cap width q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined
