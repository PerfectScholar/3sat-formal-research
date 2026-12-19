import ResidualProbeSharedSeedPairCoverFreeProjectionEntry
import ResidualProbeSharedSeedPairCoverConstantProfileNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open DemandUnions (Names)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev OW := encOption W

set_option maxHeartbeats 1700000

theorem strip_poly :
    ComputableInPolyTime (fun z : WeightedQuery × Names => strip z.1 z.2) R W := by
  let q := fst W Ns
  let w := q.fst'.snd'
  let free := ConstantProfile.free_poly.comp (w.prod (snd W Ns))
  let kept := Components.drop_poly.comp (q.fst'.fst'.prod free)
  exact (kept.prod w).prod q.snd'

theorem live_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => live z.1 z.2) R Ns := by
  let scope := snd W Ns
  let names := vertices_poly.comp (fst W Ns).fst'.fst'
  let pair := encPair Ns Ns
  have keep := filterWithInput (test := fun (z : Names × Names) x => z.1.contains x)
    (snd Ns Ns) (contains (fst pair N).fst' (snd pair N))
  exact keep.comp (names.prod scope)

attribute [local irreducible] strip live

theorem project_poly :
    ComputableInPolyTime (fun z : WeightedQuery × Names => project z.1 z.2) R R := by
  let first := strip_poly.prod (snd W Ns)
  have finish : ComputableInPolyTime (fun z : WeightedQuery × Names => (z.1,live z.1 z.2)) R R :=
    (fst W Ns).prod live_poly
  exact (finish.comp first).of_enc_eq (fun _ => rfl)

theorem normalize_poly : ComputableInPolyTime normalize W W :=
  strip_poly.comp (id'.prod (vertices_poly.comp (fst (encPair Es Es) N).fst'))

attribute [local irreducible] project ConstantProfile.offer

theorem offer_poly : ComputableInPolyTime (fun z : WeightedQuery × Names => offer z.1 z.2) R OW := by
  let i := encPair W R
  let old := fst W R
  let fresh := (snd W R).fst'
  let count := (length_list N).comp (vertices_poly.comp (fst (encPair Es Es) N).fst')
  let smaller := unary_lt' (count.comp fresh) (count.comp old)
  let fallback := smaller.ite ((optionSome W).comp fresh) (const none)
  let probe := ConstantProfile.offer_poly.comp (snd W R)
  have run := optionElimWithInput (body := fun (_ : WeightedQuery × (WeightedQuery × Names)) r => some r)
    probe fallback ((optionSome W).comp (snd i W))
  exact (run.comp ((fst W Ns).prod project_poly)).of_enc_eq (fun z => by
    cases h : ConstantProfile.offer (project z.1 z.2).1 (project z.1 z.2).2 <;> simp [offer,h])

def portfolio (width k cap depth : Nat) (q : WeightedQuery) : Option Bool :=
  let rest := normalize q
  if rest.1.1.length < q.1.1.length then
    (ConstantProfile.portfolio width k cap depth rest).orElse (fun _ => ConstantProfile.portfolio width k cap depth q)
  else ConstantProfile.portfolio width k cap depth q

theorem portfolio_exact {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio width k cap depth q = some b) : b = true ↔ weightedWithin q := by
  by_cases smaller : (normalize q).1.1.length < q.1.1.length
  · cases next : ConstantProfile.portfolio width k cap depth (normalize q) with
    | none => exact ConstantProfile.portfolio_exact (by simpa [portfolio,smaller,next] using answer)
    | some value =>
      have same : value = b := by simpa [portfolio,smaller,next] using answer
      exact same ▸ ((ConstantProfile.portfolio_exact next).trans (normalize_exact q))
  · exact ConstantProfile.portfolio_exact (by simpa [portfolio,smaller] using answer)

theorem portfolio_preserves {width k cap depth : Nat} {q : WeightedQuery} {b : Bool}
    (prior : ConstantProfile.portfolio width k cap depth q = some b) :
    portfolio width k cap depth q = some b := by
  by_cases smaller : (normalize q).1.1.length < q.1.1.length
  · cases next : ConstantProfile.portfolio width k cap depth (normalize q) with
    | none => simpa [portfolio,smaller,next] using prior
    | some value =>
      have valid := (ConstantProfile.portfolio_exact next).trans (normalize_exact q)
      have eq := Bool.eq_iff_iff.mpr (valid.trans (ConstantProfile.portfolio_exact prior).symm)
      simp [portfolio,smaller,next,eq]
  · simpa [portfolio,smaller] using prior

attribute [local irreducible] normalize ConstantProfile.portfolio

theorem portfolio_poly (width k cap depth : Nat) :
    ComputableInPolyTime (portfolio width k cap depth) W OB := by
  let old := ConstantProfile.portfolio_poly width k cap depth
  let i := encPair W W
  let count := (length_list E).comp (fst (encPair Es Es) N).fst'
  let smaller := unary_lt' (count.comp (snd W W)) (count.comp (fst W W))
  let backup := old.comp (fst W W)
  have use := optionElimWithInput (body := fun (_ : WeightedQuery × WeightedQuery) b => some b)
    (old.comp (snd W W)) backup ((optionSome B).comp (snd i B))
  have both := smaller.ite use backup
  exact (both.comp (id'.prod normalize_poly)).of_enc_eq (fun q => by
    cases h : ConstantProfile.portfolio width k cap depth (normalize q) <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection
