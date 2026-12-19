import ResidualProbeSharedSeedPairCoverComplementBridge

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut (remove_poly)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup aliases_poly lookup_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Rs := encList Ns
private abbrev W := encWeightedQuery
private abbrev OB := encOption B
private abbrev Qs := encList W
private abbrev OQs := encOption Qs
private abbrev PairCheck := encPair Es E
private abbrev PairLists := encPair Es Es
private abbrev Context := encPair W N
private abbrev Input := encPair Context PairLists

set_option maxHeartbeats 1500000

theorem mirror_poly : ComputableInPolyTime mirror E E := (snd N N).prod (fst N N)

private theorem marks_one_poly : ComputableInPolyTime (fun e : Nat × Nat => [e,mirror e]) E Es :=
  cons' id' (cons' mirror_poly (const []))

theorem without_pair_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
    withoutPair p.1 p.2) PairCheck Es :=
  remove_poly.comp ((fst Es E).prod (marks_one_poly.comp (snd Es E)))

theorem disconnected_after_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
    disconnectedAfter p.1 p.2) PairCheck B := by
  let tabulated := (aliases_poly.comp without_pair_poly).prod (snd Es E)
  let table := fst Es E
  let edge := snd Es E
  let a := lookup_poly.comp (table.prod edge.fst')
  let b := lookup_poly.comp (table.prod edge.snd')
  exact ((bool_not.comp (decide_eq' a b)).comp tabulated).of_enc_eq (fun p => by
    by_cases eq : lookup (aliases (withoutPair p.1 p.2)) p.2.1 = lookup (aliases (withoutPair p.1 p.2)) p.2.2
    <;> simp [disconnectedAfter,eq])

attribute [local irreducible] disconnectedAfter

theorem bridges_poly : ComputableInPolyTime bridges Es Es := by
  let e := snd Es E
  let forward := binary_lt' e.fst' e.snd'
  have test : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
      if p.2.1 < p.2.2 then disconnectedAfter p.1 p.2 else false) PairCheck B :=
    (forward.ite disconnected_after_poly (const false)).of_enc_eq
      (fun p => by by_cases ordered : p.2.1 < p.2.2 <;> simp [ordered])
  exact filterWithInput (test := fun h e => if e.1 < e.2 then disconnectedAfter h e else false) id' test

theorem marks_poly : ComputableInPolyTime marks Es Es :=
  flatMapWithInput (f := fun (_ : Edges) e => [e,mirror e]) id' (marks_one_poly.comp (snd Es E))

theorem retained_poly : ComputableInPolyTime (fun p : Edges × Edges => retained p.1 p.2) PairLists Es :=
  remove_poly.comp ((fst Es Es).prod (marks_poly.comp (snd Es Es)))

attribute [local irreducible] retained

theorem blocks_after_poly : ComputableInPolyTime
    (fun p : Edges × (Edges × Edges) => blocksAfter p.1 p.2.1 p.2.2) (encPair Es PairLists) Rs := by
  let pair := (retained_poly.comp (snd Es PairLists)).prod (vertices_poly.comp (fst Es PairLists))
  exact (CoverAdditive.parts_poly.comp pair).of_enc_eq (fun _ => rfl)

private theorem adjacent_poly : ComputableInPolyTime
    (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2) PairCheck B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (mirror_poly.comp e))

theorem eligible_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => eligible p.1 p.2)
    PairCheck B := by
  let g := fst Es E
  let e := snd Es E
  let a := adjacent_poly.comp (g.prod (e.fst'.prod e.fst'))
  let b := adjacent_poly.comp (g.prod (e.snd'.prod e.snd'))
  exact bool_and' (bool_not.comp a) (bool_not.comp b)

attribute [local irreducible] eligible

theorem saving_poly : ComputableInPolyTime (fun p : WeightedQuery × (Nat × Nat) => saving p.1 p.2)
    (encPair W E) N := by
  let p := fst W E
  let e := snd W E
  let ok := eligible_poly.comp (p.fst'.fst'.prod e)
  let left := WeightedTwins.readWeight_poly.comp (p.fst'.snd'.prod e.fst')
  let right := WeightedTwins.readWeight_poly.comp (p.fst'.snd'.prod e.snd')
  exact (ok.ite (binary_add' left right) (const 0)).of_enc_eq (fun q => by
    cases fits : eligible q.1.1.1 q.2 <;> simp [saving,fits])

private theorem max_list_poly : ComputableInPolyTime (fun ns : List Nat => ns.foldl max 0) Ns N := by
  have binaryMax : ComputableInPolyTime (fun p : Nat × Nat => max p.1 p.2) E N :=
    binary_max' (fst N N) (snd N N)
  have cap : PolyBounded (fun ns : List Nat => (Ns ns).length) (fun ns => (Ns ns).length+1) :=
    PolyBounded.self.add (.const 1)
  refine (foldl_spec id' (const 0) binaryMax
    (fun ns _ state => (N state).length ≤ (Ns ns).length+1) ?_ ?_ cap (fun _ _ _ _ h => h)).1
  · intro ns
    have small : (N 0).length ≤ 1 := by decide +kernel
    omega
  · intro ns before state value trace small
    have member := trace.subset (List.mem_append_right _ (List.mem_singleton_self value))
    have bound : (N value).length ≤ (Ns ns).length := length_le_encList_of_mem N member
    rcases le_total state value with grow | stay
    · rw [max_eq_right grow]
      omega
    · rwa [max_eq_left stay]

attribute [local irreducible] saving

theorem best_saving_poly : ComputableInPolyTime (fun p : WeightedQuery × Edges => bestSaving p.1 p.2)
    (encPair W Es) N := by
  let one := saving_poly.comp ((fst (encPair W Es) E).fst'.prod (snd (encPair W Es) E))
  have values := mapWithInput (f := fun (p : WeightedQuery × Edges) e => saving p.1 e) (snd W Es) one
  exact (max_list_poly.comp values).of_enc_eq (fun _ => rfl)

attribute [local irreducible] blocksAfter bestSaving

theorem plan_after_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat) × (Edges × Edges) =>
    planAfter p.1.1 p.1.2 p.2.1 p.2.2) Input OQs := by
  let ctx := fst Context PairLists
  let graphs := snd Context PairLists
  let q := ctx.fst'
  let bonus := best_saving_poly.comp (q.prod graphs.snd')
  let cheaper := binary_le' (binary_sub' ctx.snd' bonus) q.snd'
  let regions := blocks_after_poly.comp (q.fst'.fst'.prod graphs)
  let ordinary := ComplementJoin.plan_with_poly.comp (ctx.prod regions)
  exact (cheaper.ite (const (some [IndependentJoin.accepted])) ordinary).of_enc_eq (fun p => by
    by_cases ok : p.1.2 - bestSaving p.1.1 p.2.2 ≤ p.1.1.2 <;> simp [planAfter,ok])

attribute [local irreducible] ComplementJoin.complement ComplementJoin.totalCost bridges planAfter

theorem plan_poly : ComputableInPolyTime plan W OQs := by
  let graph := (fst (encPair Es Es) N).fst'
  let saved := ((id' (encIn := W)).prod ComplementJoin.total_cost_poly).prod
    (ComplementJoin.complement_poly.comp graph)
  let h := snd Context Es
  let ready := (fst Context Es).prod (h.prod (bridges_poly.comp h))
  exact (plan_after_poly.comp (ready.comp saved)).of_enc_eq (fun _ => rfl)

def solve (q : WeightedQuery) : Option Bool := (plan q).bind ComplementJoin.finish

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : plan q with
  | none => simp [solve,found] at answer
  | some ps =>
    have hit : ComplementJoin.finish ps = some b := by simpa [solve,found] using answer
    exact (ComplementJoin.finish_exact hit).trans (plan_exact found)

theorem solve_poly : ComputableInPolyTime solve W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) qs => ComplementJoin.finish qs) plan_poly
    (const none) (ComplementJoin.finish_poly.comp (snd W Qs))).of_enc_eq
    (fun q => by cases found : plan q <;> simp [solve,found])

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => ComplementJoin.portfolio width q)

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (answer : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : solve q with
  | none => exact ComplementJoin.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : ComplementJoin.portfolio width q = some b) : portfolio width q = some b := by
  cases found : solve q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (ComplementJoin.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (ComplementJoin.portfolio_poly width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge
