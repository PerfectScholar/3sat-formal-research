import ResidualProbeSharedSeedPairCoverComponentBandProbeRound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery encWeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev OW := encOption W
private abbrev BN := encPair N N
private abbrev R := encPair Es BN
private abbrev Rs := encList R
private abbrev Result := encPair OB R
private abbrev Results := encList Result

set_option maxHeartbeats 1500000

theorem probe_at_poly : ComputableInPolyTime (fun p : (Nat × Band) × Band =>
    probeAt p.1.1 p.1.2 p.2) (encPair (encPair N BN) BN) N := by
  let base := fst (encPair N BN) BN
  let old := base.snd'
  let b := base.fst'
  let rest := snd (encPair N BN) BN
  let mid := binary_add' old.fst' (binary_div' (binary_sub' old.snd' old.fst') (const 2))
  let right := binary_sub' b rest.fst'
  let left := binary_sub' b rest.snd'
  let high := (binary_le' mid right).ite mid right
  let clamped := (binary_le' left high).ite high left
  exact ((binary_le' rest.snd' b).ite clamped high).of_enc_eq (fun p => by
    simp only [probeAt,midpoint,gap,Nat.min_def,Nat.max_def,decide_eq_true_eq])

private abbrev RespondArg := (Nat × Band) × Row × (Nat × Option Bool)
private abbrev RespondEnc := encPair (encPair N BN) (encPair R (encPair N OB))

theorem respond_poly : ComputableInPolyTime (fun p : RespondArg =>
    respond p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) RespondEnc Result := by
  let input := fst RespondEnc B
  let parameters := input.fst'
  let r := input.snd'.fst'
  let t := input.snd'.snd'.fst'
  let v := snd RespondEnc B
  let yes := binary_le' (binary_add' t parameters.snd'.snd') parameters.fst'
  let no := binary_le' parameters.fst' (binary_add' t parameters.snd'.fst')
  let keep := ((optionSome B).comp v).prod r
  let positive := (const (encOut := OB) none).prod (r.fst'.prod (r.snd'.fst'.prod t))
  let negative := (const (encOut := OB) none).prod (r.fst'.prod ((binary_add' t (const 1)).prod r.snd'.snd'))
  let after := v.ite (yes.ite keep positive) (no.ite keep negative)
  let noReply := (const (encOut := OB) none).prod ((snd (encPair N BN) (encPair R (encPair N OB))).fst')
  exact (optionElimWithInput (body := fun (p : RespondArg) v =>
      respond p.1.1 p.1.2 p.2.1 p.2.2.1 (some v))
    (snd (encPair N BN) (encPair R (encPair N OB))).snd'.snd' noReply
    (after.of_enc_eq (fun ⟨p,v⟩ => by cases v <;> simp [respond,decide_eq_true_eq]))).of_enc_eq
    (fun p => by cases p.2.2.2 <;> rfl)

private abbrev Context := encPair W BN

theorem inspect_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : (WeightedQuery × Band) × Row => inspect cap width p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (encPair Context R) Result := by
  let left := fst Context R
  let r := snd Context R
  let q := left.fst'
  let total := left.snd'
  let others := (binary_sub' total.fst' r.snd'.fst').prod (binary_sub' total.snd' r.snd'.snd')
  let trial := probe_at_poly.comp ((q.snd'.prod r.snd').prod others)
  let reply := (ComponentBands.portfolio_poly cap width).comp ((r.fst'.prod q.fst'.snd').prod trial)
  let work := respond_poly.comp ((q.snd'.prod others).prod (r.prod (trial.prod reply)))
  exact ((binary_lt' r.snd'.fst' r.snd'.snd').ite work ((const none).prod r)).of_enc_eq
    (fun p => by by_cases h : p.2.2.1 < p.2.2.2 <;> simp [inspect,otherBounds,h])

theorem offers_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Row => offers cap width p.1 p.2) (encPair W Rs) Results := by
  let I := encPair W Rs
  let packed := (id' (encIn := I)).prod (totals_poly.comp (snd W Rs))
  let base := fst I BN
  let total := snd I BN
  let budget := base.fst'.snd'
  let check := bool_and' (binary_le' total.fst' budget) (binary_lt' budget total.snd')
  let go := mapWithInput (f := fun (p : (WeightedQuery × List Row) × Band) r =>
    inspect cap width p.1.1.1.2 p.1.1.2 p.2 r) base.snd'
    ((inspect_poly cap width).comp (((fst (encPair I BN) R).fst'.fst'.prod (fst (encPair I BN) R).snd').prod
      (snd (encPair I BN) R)))
  let skip := (map ((const (encOut := OB) none).prod (id' (encIn := R)))).comp base.snd'
  exact ((check.ite go skip).comp packed).of_enc_eq (fun p => by
    by_cases h : (totals p.2).1 ≤ p.1.2 ∧ p.1.2 < (totals p.2).2 <;> simp [offers,h,Bool.and_eq_true])

theorem settle_poly (cap : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Response => settle cap p.1 p.2) (encPair W Results) OB := by
  let I := encPair W Results
  let results := snd W Results
  let first := CoverEliminate.Order.Blocks.findSome_poly (offer := fun (_ : WeightedQuery × List Response) r =>
    r.1) results (snd I Result).fst'
  let shifted := apply_rows_poly.comp ((fst W Results).prod ((map (snd OB R)).comp results))
  let continued := optionElimWithInput (body := fun (_ : WeightedQuery × List Response) q => continueWith cap q)
    shifted (const none) ((continue_poly cap).comp (snd I W))
  let decided := optionElimWithInput (body := fun (_ : WeightedQuery × List Response) v => some v)
    first continued ((optionSome B).comp (snd I B))
  exact decided.of_enc_eq (fun p => by
    change OB (settle cap p.1 p.2) = OB ((p.2.findSome? Prod.fst).elim
      ((applyRows p.1 (updated p.2)).elim none (continueWith cap)) some)
    cases found : p.2.findSome? Prod.fst <;> cases moved : applyRows p.1 (updated p.2) <;>
      simp [settle,found,moved])

theorem sweep_poly (cap width : Nat) : ComputableInPolyTime (sweep cap width) W OB := by
  let rows := (catalog_poly cap).comp (fst (encPair Es Es) N)
  let results := (offers_poly cap width).comp ((id' (encIn := W)).prod rows)
  exact ((settle_poly cap).comp ((id' (encIn := W)).prod results)).of_enc_eq (fun _ => rfl)

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB := by
  let result := optionElimWithInput (body := fun (_ : WeightedQuery) v => some v) (sweep_poly cap width)
    (ComponentBands.portfolio_poly cap width) ((optionSome B).comp (snd W B))
  exact result.of_enc_eq (fun q => by cases h : sweep cap width q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe
