import ResidualProbeSharedSeedPairCoverComponentBandFlanks
import ResidualProbeSharedSeedPairCoverComponentBandRepeatNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev X := encPair Es Es
private abbrev OB := encOption B
private abbrev BN := encPair N N
private abbrev R := encPair Es BN
private abbrev Rs := encList R
private abbrev Result := encPair OB R
private abbrev Results := encList Result
private abbrev T := encPair N B
private abbrev OT := encOption T
private abbrev S := encPair (encOption OB) Rs

set_option maxHeartbeats 1800000

theorem positions_poly : ComputableInPolyTime positions BN BN := by
  let low := fst N N
  let up := snd N N
  let third := binary_div' (binary_sub' up low) (const 3)
  exact ((binary_add' low third).prod (binary_sub' (binary_sub' up (const 1)) third)).of_enc_eq (fun _ => rfl)

private theorem try_at_poly {oracle : Oracle} (native : ComputableInPolyTime oracle W OB) :
    ComputableInPolyTime (fun p : (Input × Nat) × Nat => tryAt oracle p.1.1 p.1.2 p.2)
      (encPair (encPair X N) N) OT := by
  let I := encPair (encPair X N) N
  let input := fst (encPair X N) N
  let budget := snd (encPair X N) N
  let response := native.comp (input.fst'.prod budget)
  let tagged := optionMapWithInput (f := fun (p : (Input × Nat) × Nat) v => (p.2,v))
    response ((fst I B).snd'.prod (snd I B))
  exact ((decide_eq' budget input.snd').ite (const (encOut := OT) none) tagged).of_enc_eq
    (fun p => by by_cases h : p.2 = p.1.2 <;> cases reply : oracle (p.1.1,p.2) <;>
      simp [tryAt,h,reply])

theorem pick_poly {oracle : Oracle} (native : ComputableInPolyTime oracle W OB) :
    ComputableInPolyTime (fun p : (Input × Nat) × Band => pick oracle p.1.1 p.1.2 p.2)
      (encPair (encPair X N) BN) OT := by
  let I := encPair (encPair X N) BN
  let J := encPair I BN
  let input := (id' (encIn := I)).prod (positions_poly.comp (snd (encPair X N) BN))
  let probes := snd I BN
  let letCtx := (fst I BN).fst'
  let first := (try_at_poly native).comp (letCtx.prod probes.fst')
  let second := (try_at_poly native).comp (letCtx.prod probes.snd')
  let follow := (decide_eq' probes.snd' probes.fst').ite (const (encOut := OT) none) second
  let combined := optionElimWithInput (body := fun (_ : ((Input × Nat) × Band) × Band) t => some t)
    first follow ((optionSome T).comp (snd J T))
  exact (combined.comp input).of_enc_eq (fun p => by
    cases h : tryAt oracle p.1.1 p.1.2 (positions p.2).1 <;>
      by_cases same : (positions p.2).2 = (positions p.2).1 <;> simp [pick,h,same])

private abbrev Q := encPair (encPair W BN) R

theorem inspect_poly {oracle : Oracle} (native : ComputableInPolyTime oracle W OB) :
    ComputableInPolyTime (fun p : (WeightedQuery × Band) × Row =>
      inspect oracle p.1.1.1.2 p.1.1.2 p.1.2 p.2) Q Result := by
  let I := encPair W BN
  let context := fst I R
  let q := context.fst'
  let r := snd I R
  let total := context.snd'
  let rest := (binary_sub' total.fst' r.snd'.fst').prod (binary_sub' total.snd' r.snd'.snd')
  let primary := probe_at_poly.comp ((q.snd'.prod r.snd').prod rest)
  let trials := (pick_poly native).comp (((r.fst'.prod q.fst'.snd').prod primary).prod r.snd')
  let remembered := (q.snd'.prod rest).prod r
  let known := remembered.comp (fst Q T)
  let trial := snd Q T
  let respondArgs := known.fst'.prod (known.snd'.prod (trial.fst'.prod ((optionSome B).comp trial.snd')))
  let skip := (const (encOut := OB) none).prod r
  have available : ComputableInPolyTime (fun p : ((WeightedQuery × Band) × Row) × Trial =>
      respond p.1.1.1.2 (otherBounds p.1.1.2 p.1.2) p.1.2 p.2.1 (some p.2.2))
      (encPair Q T) Result :=
    (respond_poly.comp respondArgs).of_enc_eq (fun _ => rfl)
  let run := optionElimWithInput (body := fun (p : (WeightedQuery × Band) × Row) t =>
    respond p.1.1.2 (otherBounds p.1.2 p.2) p.2 t.1 (some t.2))
    trials skip available
  exact ((binary_lt' r.snd'.fst' r.snd'.snd').ite run skip).of_enc_eq (fun p => by
    change Result (inspect oracle p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
      Result (if decide (p.2.2.1 < p.2.2.2) = true then
        (pick oracle (p.2.1,p.1.1.1.2) (probeAt p.1.1.2 p.2.2 (otherBounds p.1.2 p.2)) p.2.2).elim
          (none,p.2) (fun t => respond p.1.1.2 (otherBounds p.1.2 p.2) p.2 t.1 (some t.2))
        else (none,p.2))
    by_cases openBand : p.2.2.1 < p.2.2.2
    · cases checked : pick oracle (p.2.1,p.1.1.1.2)
          (probeAt p.1.1.2 p.2.2 (otherBounds p.1.2 p.2)) p.2.2 with
      | none => simp [inspect,openBand,checked]
      | some tv =>
        cases tv
        simp [inspect,openBand,checked]
    · simp [inspect,openBand])

theorem offers_poly {oracle : Oracle} (native : ComputableInPolyTime oracle W OB) :
    ComputableInPolyTime (fun p : WeightedQuery × List Row => offers oracle p.1 p.2)
      (encPair W Rs) Results := by
  let I := encPair W Rs
  let J := encPair I BN
  let prep := (id' (encIn := I)).prod (totals_poly.comp (snd W Rs))
  let info := fst J R
  let scans := mapWithInput (f := fun (p : (WeightedQuery × List Row) × Band) r =>
    inspect oracle p.1.1.1.2 p.1.1.2 p.2 r) (fst I BN).snd'
    ((inspect_poly native).comp ((info.fst'.fst'.prod info.snd').prod (snd J R)))
  exact (scans.comp prep).of_enc_eq (fun _ => rfl)

def sweep (cap width : Nat) (q : WeightedQuery) (rows : List Row) : Option Bool :=
  settle cap q (offers (ComponentBands.portfolio cap width) q rows)

private theorem sweep_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Row => sweep cap width p.1 p.2)
      (encPair W Rs) OB :=
  ((settle_poly cap).comp ((fst W Rs).prod (offers_poly (ComponentBands.portfolio_poly cap width)))).of_enc_eq
    (fun _ => rfl)

def finish (cap width : Nat) (q : WeightedQuery) (s : Repeated.State) : Option Bool :=
  if s.1 = some none then
    (sweep cap width q s.2).orElse fun _ => Repeated.finish cap q s
  else Repeated.finish cap q s

theorem finish_exact {cap width : Nat} {q : WeightedQuery} {s : Repeated.State} {v : Bool}
    (valid : Repeated.Sound cap width q s) (answer : finish cap width q s = some v) :
    v = true ↔ weightedWithin q := by
  by_cases silent : s.1 = some none
  · cases found : sweep cap width q s.2 with
    | none => exact Repeated.finish_exact valid (by simpa [finish,silent,found] using answer)
    | some reply =>
      have eq : reply = v := by simpa [finish,silent,found] using answer
      subst reply
      exact sweep_exact (fun _ _ => ComponentBands.portfolio_exact) valid found
  · exact Repeated.finish_exact valid (by simpa [finish,silent] using answer)

private theorem finish_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × Repeated.State => finish cap width p.1 p.2)
      (encPair W S) OB := by
  let I := encPair W S
  let state := snd W S
  let blocked := decide_eq' state.fst' (const (some none))
  let old := Repeated.finish_poly cap
  let next := (sweep_poly cap width).comp ((fst W S).prod state.snd')
  let combined := optionElimWithInput (body := fun (_ : WeightedQuery × Repeated.State) v => some v)
    next old ((optionSome B).comp (snd I B))
  exact (blocked.ite combined old).of_enc_eq (fun p => by
    by_cases h : p.2.1 = some none <;> cases found : sweep cap width p.1 p.2.2 <;> simp [finish,h,found])

def solve (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  finish cap width q (Repeated.run cap width q)

theorem solve_exact {cap width : Nat} {q : WeightedQuery} {v : Bool} (answer : solve cap width q = some v) :
    v = true ↔ weightedWithin q :=
  finish_exact (Repeated.steps_sound cap width q (Repeated.fuel cap q)) answer

theorem solve_poly (cap width : Nat) : ComputableInPolyTime (solve cap width) W OB :=
  ((finish_poly cap width).comp ((id' (encIn := W)).prod (Repeated.run_poly cap width))).of_enc_eq (fun _ => rfl)

theorem solve_preserves {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (old : Repeated.solve cap width q = some v) : solve cap width q = some v := by
  let s := Repeated.run cap width q
  change Repeated.finish cap q s = some v at old
  have valid : Repeated.Sound cap width q s := Repeated.steps_sound cap width q (Repeated.fuel cap q)
  change finish cap width q s = some v
  by_cases silent : s.1 = some none
  · cases found : sweep cap width q s.2 with
    | none => simp [finish,silent,found,old]
    | some reply =>
      have check := sweep_exact (fun _ _ => ComponentBands.portfolio_exact) valid found
      have agree : reply = v := Bool.eq_iff_iff.mpr (check.trans (Repeated.finish_exact valid old).symm)
      simp [finish,silent,found,agree]
  · simp [finish,silent,old]

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap width q).orElse fun _ => SharedProbe.portfolio cap width q

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (answer : portfolio cap width q = some v) : v = true ↔ weightedWithin q := by
  cases found : solve cap width q with
  | none => exact SharedProbe.portfolio_exact (by simpa [portfolio,found] using answer)
  | some reply =>
    have eq : reply = v := by simpa [portfolio,found] using answer
    exact eq ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (previous : Repeated.portfolio cap width q = some v) : portfolio cap width q = some v := by
  cases prior : Repeated.solve cap width q with
  | some reply =>
    have eq : reply = v := by simpa [Repeated.portfolio,prior] using previous
    exact by simp [portfolio,solve_preserves prior,eq]
  | none =>
    have old : SharedProbe.portfolio cap width q = some v := by simpa [Repeated.portfolio,prior] using previous
    cases found : solve cap width q with
    | none => simp [portfolio,found,old]
    | some reply =>
      have eq := Bool.eq_iff_iff.mpr ((solve_exact found).trans (SharedProbe.portfolio_exact old).symm)
      simp [portfolio,found,eq]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap width)
    (SharedProbe.portfolio_poly cap width) ((optionSome B).comp (snd W B))).of_enc_eq
    (fun q => by cases h : solve cap width q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks
