import ResidualProbeSharedSeedPairCoverComplementSeparator

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open CoverEliminate.Order.Interface (candidates_poly)
open CoverSeparator (remaining_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev Rs := encList Ns
private abbrev G := encPair Es Ns
private abbrev S := encPair Ns Rs
private abbrev OS := encOption S
private abbrev W := encWeightedQuery
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev Ws := encList W
private abbrev OWs := encOption Ws
private abbrev Context := encPair W N
private abbrev Memo := encPair W (encPair N (encPair N Ns))

set_option maxHeartbeats 1500000

theorem input_poly : ComputableInPolyTime input Es G :=
  ComplementJoin.complement_poly.prod vertices_poly

theorem cuts_poly (cap : Nat) : ComputableInPolyTime (cuts cap) Ns Rs := by
  induction cap with
  | zero => exact const []
  | succ k prior => exact listAppend' prior (candidates_poly (k+1))

attribute [local irreducible] CoverAdditive.parts CoverSeparator.remaining

theorem lobes_poly : ComputableInPolyTime (fun p : Input × List Nat => lobes p.1 p.2)
    (encPair G Ns) Rs := by
  let base := fst G Ns
  let names := remaining_poly.comp (base.snd'.prod (snd G Ns))
  let packet := base.fst'.prod names
  exact (CoverAdditive.parts_poly.comp packet).of_enc_eq (fun _ => rfl)

attribute [local irreducible] lobes

theorem offer_poly : ComputableInPolyTime (fun p : Input × List Nat => offer p.1 p.2) (encPair G Ns) OS := by
  let prepared := (snd G Ns).prod lobes_poly
  let enough := bool_not.comp (unary_le' ((length_list Ns).comp (snd Ns Rs)) (const (encOut := U) 1))
  exact ((enough.ite (optionSome S) (const none)).comp prepared).of_enc_eq (fun p => by
    by_cases split : 1 < (lobes p.1 p.2).length <;> simp [offer,split])

attribute [local irreducible] input cuts offer

theorem discover_poly (cap : Nat) : ComputableInPolyTime (discover cap) Es OS := by
  let search := CoverEliminate.Order.Blocks.findSome_poly (offer := offer)
    ((cuts_poly cap).comp (snd Es Ns)) offer_poly
  exact (search.comp input_poly).of_enc_eq (fun _ => rfl)

theorem quote_lobe_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat × Nat × List Nat) × List Nat =>
    quoteLobe p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) (encPair Memo Ns) OW := by
  let memo := fst Memo Ns
  let q := memo.fst'
  let part := snd Memo Ns
  let joined := listAppend' memo.snd'.snd'.snd' part
  let lobeMass := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod part)
  let mass := binary_add' memo.snd'.snd'.fst' lobeMass
  let outside := binary_sub' memo.snd'.fst' mass
  exact (ComplementJoin.quote_after_poly.comp ((q.prod joined).prod outside)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] quoteLobe

private theorem as_list_poly : ComputableInPolyTime (Option.toList (α := WeightedQuery)) OW Ws :=
  (optionElimWithInput (body := fun (_ : Option WeightedQuery) q => [q]) (id' (encIn := OW))
    (const (encOut := Ws) []) (cons' (snd OW W) (const []))).of_enc_eq (fun q => by cases q <;> rfl)

theorem quotes_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat) × Split =>
    quotes p.1.1 p.1.2 p.2) (encPair Context S) Ws := by
  let ctx := fst Context S
  let found := snd Context S
  let cut := found.fst'
  let cutMass := CoverPlateau.listScore_poly.comp (ctx.fst'.fst'.snd'.prod cut)
  let memo := ctx.fst'.prod (ctx.snd'.prod (cutMass.prod cut))
  let J := encPair Memo Rs
  let stored := (fst J Ns).fst'
  let packet := stored.prod (snd J Ns)
  let emitted := (as_list_poly.comp quote_lobe_poly).comp packet
  let all := flatMapWithInput
    (f := fun (p : (WeightedQuery × Nat × Nat × List Nat) × List (List Nat)) part =>
      (quoteLobe p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 part).toList) (snd Memo Rs) emitted
  exact (all.comp (memo.prod found.snd')).of_enc_eq (fun _ => by
    simp [quotes,List.filterMap_eq_flatMap_toList])

attribute [local irreducible] quotes discover ComplementJoin.totalCost

theorem plan_poly (cap : Nat) : ComputableInPolyTime (plan cap) W OWs := by
  let q := fst W S
  let weighted := q.prod (ComplementJoin.total_cost_poly.comp q)
  let result := quotes_poly.comp (weighted.prod (snd W S))
  let graph := (fst (encPair Es Es) N).fst'
  exact (optionMapWithInput (f := fun q data => quotes q (ComplementJoin.totalCost q) data)
    ((discover_poly cap).comp graph) result).of_enc_eq (fun _ => rfl)

def solve (cap : Nat) (q : WeightedQuery) : Option Bool := (plan cap q).bind ComplementJoin.finish

theorem solve_exact {cap : Nat} {q : WeightedQuery} {b : Bool} (answer : solve cap q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : plan cap q with
  | none => simp [solve,found] at answer
  | some ps =>
    have hit : ComplementJoin.finish ps = some b := by simpa [solve,found] using answer
    exact (ComplementJoin.finish_exact hit).trans (plan_exact found)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) qs => ComplementJoin.finish qs)
    (plan_poly cap) (const none) (ComplementJoin.finish_poly.comp (snd W Ws))).of_enc_eq
    (fun q => by cases found : plan cap q <;> simp [solve,found])

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap q).orElse (fun _ => ComplementBridge.portfolio width q)

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio cap width q = some b) : b = true ↔ weightedWithin q := by
  cases found : solve cap q with
  | none => exact ComplementBridge.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : ComplementBridge.portfolio width q = some b) : portfolio cap width q = some b := by
  cases found : solve cap q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (ComplementBridge.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap)
    (ComplementBridge.portfolio_poly width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve cap q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator
