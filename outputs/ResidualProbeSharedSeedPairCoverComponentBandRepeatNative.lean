import ResidualProbeSharedSeedPairCoverComponentBandRepeatRun
import ResidualProbeSharedSeedPairCoverComponentBandProbeNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)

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
private abbrev Result := encPair OB R
private abbrev Results := encList Result
private abbrev S := encPair StatusEnc Rs

set_option maxHeartbeats 1800000

private theorem judge_poly : ComputableInPolyTime (fun p : WeightedQuery × List Row => judge p.1 p.2)
    (encPair W Rs) OB := by
  let I := encPair W Rs
  let input := (id' (encIn := I)).prod (totals_poly.comp (snd W Rs))
  let money := (fst I BN).fst'.snd'
  let bounds := snd I BN
  let yes := binary_le' bounds.snd' money
  let no := binary_lt' money bounds.fst'
  exact ((yes.ite (const (encOut := OB) (some true))
    (no.ite (const (encOut := OB) (some false)) (const (encOut := OB) none))).comp input).of_enc_eq
    (fun p => by by_cases high : (totals p.2).2 ≤ p.1.2 <;>
      by_cases low : p.1.2 < (totals p.2).1 <;> simp [judge,high,low])

private theorem vote_poly : ComputableInPolyTime (fun p : WeightedQuery × List Response => vote p.1 p.2)
    (encPair W Results) OB := by
  let I := encPair W Results
  let results := snd W Results
  let first := CoverEliminate.Order.Blocks.findSome_poly (offer := fun (_ : WeightedQuery × List Response) r =>
    r.1) results (snd I Result).fst'
  let other := judge_poly.comp ((fst W Results).prod ((map (snd OB R)).comp results))
  let combined := optionElimWithInput (body := fun (_ : WeightedQuery × List Response) b => some b)
    first other ((optionSome B).comp (snd I B))
  exact combined.of_enc_eq (fun p => by cases h : p.2.findSome? Prod.fst <;> simp [vote,h,updated])

theorem mark_poly : ComputableInPolyTime (fun p : (WeightedQuery × List Row) × List Response =>
    mark p.1.1 p.1.2 p.2) (encPair (encPair W Rs) Results) StatusEnc := by
  let I := encPair (encPair W Rs) Results
  let results := snd (encPair W Rs) Results
  let prior := (fst (encPair W Rs) Results).snd'
  let proposed := vote_poly.comp ((fst (encPair W Rs) Results).fst'.prod results)
  let eq := decide_eq' ((map (snd OB R)).comp results) prior
  let absent := eq.ite (const (encOut := StatusEnc) (some none)) (const (encOut := StatusEnc) none)
  let accepted := (optionSome OB).comp ((optionSome B).comp (snd I B))
  let result := optionElimWithInput (body := fun (_ : (WeightedQuery × List Row) × List Response) b =>
    some (some b)) proposed absent accepted
  exact result.of_enc_eq (fun p => by
    change StatusEnc (mark p.1.1 p.1.2 p.2) =
      StatusEnc ((vote p.1.1 p.2).elim
        (if decide (updated p.2 = p.1.2) = true then some none else none) (fun b => some (some b)))
    cases h : vote p.1.1 p.2 <;> simp [mark,h])

private theorem scan_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Row => scan cap width p.1 p.2) (encPair W Rs) S := by
  let I := encPair W Rs
  let input := (id' (encIn := I)).prod (offers_poly cap width)
  let rows := (map (snd OB R)).comp (snd I Results)
  exact ((mark_poly.prod rows).comp input).of_enc_eq (fun _ => rfl)

theorem advance_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × State => advance cap width p.1 p.2) (encPair W S) S := by
  let I := encPair W S
  let s := snd W S
  let fresh := (scan_poly cap width).comp ((fst W S).prod s.snd')
  let run := optionElimWithInput (body := fun (p : WeightedQuery × State) (_ : Option Bool) => p.2)
    s.fst' fresh (fst I OB).snd'
  exact run.of_enc_eq (fun p => by cases h : p.2.1 <;> simp [advance,h])

theorem start_poly (cap : Nat) : ComputableInPolyTime (start cap) W S :=
  ((const (encOut := StatusEnc) none).prod ((catalog_poly cap).comp (fst (encPair Es Es) N))).of_enc_eq
    (fun _ => rfl)

private theorem potential_le_bits (rows : List Row) : potential rows ≤ (Rs rows).length := by
  induction rows with
  | nil => decide +kernel
  | cons r rows ih =>
    have smaller : (gap r.2).size ≤ r.2.2.size := Nat.size_le_size (Nat.sub_le ..)
    simp only [potential,length_encList,List.map_cons,List.sum_cons,length_encPair,
      encNat_apply,Nat.size_eq_bits_len] at ih ⊢
    omega

theorem words_bounded {old next : List Row} (refined : List.Forall₂ Refines old next)
    (ordered : ∀ r ∈ next, r.2.1 ≤ r.2.2) : (Rs next).length ≤ 3*(Rs old).length := by
  induction refined with
  | nil => decide +kernel
  | @cons a b as bs head _ ih =>
    have hi := Nat.size_le_size head.2.2
    have lo := Nat.size_le_size ((ordered b (List.mem_cons_self ..)).trans head.2.2)
    have tail := ih (fun r hr => ordered r (List.mem_cons_of_mem _ hr))
    simp only [length_encList,List.map_cons,List.sum_cons,length_encPair,encNat_apply,
      Nat.size_eq_bits_len,head.1] at tail ⊢
    omega

theorem status_bits (s : Status) : (StatusEnc s).length ≤ 3 := by
  rcases s with _ | (_ | b) <;>
    simp [encOption_none,encOption_some,encBool_apply]

def fuel (cap : Nat) (q : WeightedQuery) : Nat := (Rs (start cap q).2).length+1

theorem fuel_poly (cap : Nat) : ComputableInPolyTime (fuel cap) W U :=
  unary_add' ((encoding_length Rs).comp (start_poly cap).snd') (const 1)

def run (cap width : Nat) (q : WeightedQuery) : State := steps cap width q (fuel cap q)

theorem run_stops (cap width : Nat) (q : WeightedQuery) : (run cap width q).1.isSome = true :=
  enough_steps_stop cap width q _ (Nat.lt_succ_of_le (potential_le_bits (start cap q).2))

theorem run_stalled {cap width : Nat} {q : WeightedQuery} (h : (run cap width q).1 = some none) :
    Stalled cap width q (run cap width q).2 := (steps_sound cap width q (fuel cap q)).stalled h

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W S := by
  have bound := (PolyBounded.const 7).add ((PolyBounded.const 3).mul ((start_poly cap).snd').polyBounded_length)
  have iterated := ComputableInPolyTime.iterateWith (step := advance cap width) (id' (encIn := W))
    (fuel_poly cap) (start_poly cap) (advance_poly cap width) bound
    (fun q i _ => by
      change (S (steps cap width q i)).length ≤ _
      rw [length_encPair]
      have status := status_bits (steps cap width q i).1
      have words := words_bounded (steps_refine cap width q i) (fun r hr => by
        have certified := (steps_sound cap width q i).valid r hr
        exact certified.lower _ certified.upper)
      omega)
  exact iterated.of_enc_eq (fun _ => rfl)

theorem finish_poly (cap : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × State => finish cap p.1 p.2) (encPair W S) OB := by
  let I := encPair W S
  let s := snd W S
  let reduced := apply_rows_poly.comp ((fst W S).prod s.snd')
  let continuation := optionElimWithInput (body := fun (_ : WeightedQuery × State) q => continueWith cap q)
    reduced (const none) ((continue_poly cap).comp (snd I W))
  let reply := optionElimWithInput (body := fun (_ : WeightedQuery × State) (o : Option Bool) => o)
    s.fst' (const (encOut := OB) none) (snd I OB)
  let settled := optionElimWithInput (body := fun (_ : WeightedQuery × State) v => some v)
    reply continuation ((optionSome B).comp (snd I B))
  exact settled.of_enc_eq (fun p => by
    cases h : p.2.1 with
    | none => cases reduced : applyRows p.1 p.2.2 <;> simp [finish,h,reduced]
    | some res => cases res <;> cases reduced : applyRows p.1 p.2.2 <;> simp [finish,h,reduced])

def solve (cap width : Nat) (q : WeightedQuery) : Option Bool := finish cap q (run cap width q)

theorem solve_exact {cap width : Nat} {q : WeightedQuery} {v : Bool} (h : solve cap width q = some v) :
    v = true ↔ weightedWithin q := finish_exact (steps_sound cap width q (fuel cap q)) h

theorem solve_poly (cap width : Nat) : ComputableInPolyTime (solve cap width) W OB :=
  ((finish_poly cap).comp ((id' (encIn := W)).prod (run_poly cap width))).of_enc_eq (fun _ => rfl)

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap width q).orElse fun _ => SharedProbe.portfolio cap width q

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (h : portfolio cap width q = some v) : v = true ↔ weightedWithin q := by
  cases found : solve cap width q with
  | none => exact SharedProbe.portfolio_exact (by simpa [portfolio,found] using h)
  | some d =>
    have same : d = v := by simpa [portfolio,found] using h
    exact same ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (previous : SharedProbe.portfolio cap width q = some v) : portfolio cap width q = some v := by
  cases found : solve cap width q with
  | none => simp [portfolio,found,previous]
  | some d =>
    have same : d = v := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (SharedProbe.portfolio_exact previous).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap width)
    (SharedProbe.portfolio_poly cap width) ((optionSome B).comp (snd W B))).of_enc_eq
    (fun q => by cases h : solve cap width q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated
