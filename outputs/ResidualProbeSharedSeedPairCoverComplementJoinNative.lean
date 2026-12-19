import ResidualProbeSharedSeedPairCoverComplementJoin

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open FactoredRewrite.Partial.Closure

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Rs := encList Ns
private abbrev W := encWeightedQuery
private abbrev OW := encOption W
private abbrev OB := encOption B
private abbrev Qs := encList W
private abbrev OQs := encOption Qs
private abbrev Context := encPair W N
private abbrev QPart := encPair Context Ns

set_option maxHeartbeats 1500000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
      (encPair Es E) B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem complement_poly : ComputableInPolyTime complement Es Es := by
  let G := encPair Es Ns
  let R := encPair G N
  let p := fst R N
  let a := p.snd'
  let b := snd R N
  let above := bool_not.comp (decide_eq' a b)
  let absent := bool_not.comp (adjacent_poly.comp (p.fst'.fst'.prod (a.prod b)))
  have neighbors := filterWithInput
    (test := fun (p : (Edges × List Nat) × Nat) b => decide (p.2 ≠ b) && !adjacent p.1.1 p.2 b)
    (fst G N).snd' (bool_and' above absent)
  have row := mapWithInput (f := fun (p : (Edges × List Nat) × Nat) b => (p.2,b)) neighbors (a.prod b)
  have full := flatMapWithInput (f := fun (p : Edges × List Nat) a =>
    (p.2.filter fun b => decide (a ≠ b) && !adjacent p.1 a b).map (a,·)) (snd Es Ns) row
  exact full.comp (id'.prod vertices_poly)

attribute [local irreducible] complement

theorem blocks_poly : ComputableInPolyTime blocks Es Rs := by
  let input := complement_poly.prod vertices_poly
  exact (CoverAdditive.parts_poly.comp input).of_enc_eq (fun _ => rfl)

theorem total_cost_poly : ComputableInPolyTime totalCost W N := by
  let input := fst (encPair Es Es) N
  exact CoverPlateau.listScore_poly.comp (input.snd'.prod (vertices_poly.comp input.fst'))

theorem reserve_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat) × List Nat =>
    reserve p.1.1 p.1.2 p.2) QPart N := by
  let p := fst Context Ns
  let mass := CoverPlateau.listScore_poly.comp (p.fst'.fst'.snd'.prod (snd Context Ns))
  exact binary_sub' p.snd' mass

private theorem price_or_keep_poly : ComputableInPolyTime
    (fun q : WeightedQuery =>
      match RookComponentPrice.minimum q.1 with
      | some price => if price ≤ q.2 then some IndependentJoin.accepted else none
      | none => some q) W OW := by
  let price := RookComponentPrice.minimum_poly.comp (fst (encPair Es Es) N)
  let payable := binary_le' (snd W N) (fst W N).snd'
  let result := payable.ite (const (encOut := OW) (some IndependentJoin.accepted)) (const none)
  exact (optionElimWithInput (body := fun (q : WeightedQuery) price =>
    if price ≤ q.2 then some IndependentJoin.accepted else none)
      price (optionSome W) (result.of_enc_eq (fun p => by
        by_cases ok : p.2 ≤ p.1.2 <;> simp [ok]))).of_enc_eq (fun q => by
          cases h : RookComponentPrice.minimum q.1 <;> simp [h])

attribute [local irreducible] reserve

private abbrev Charged := encPair (encPair W Ns) N

theorem quote_after_poly : ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × Nat =>
    quoteAfter p.1.1 p.1.2 p.2) Charged OW := by
  let stored := fst (encPair W Ns) N
  let q := stored.fst'
  let part := stored.snd'
  let outside := snd (encPair W Ns) N
  let enough := binary_le' outside q.snd'
  let subgraph := CoverPlateau.inner_poly.comp (q.fst'.fst'.prod part)
  let next := (subgraph.prod q.fst'.snd').prod (binary_sub' q.snd' outside)
  exact (enough.ite (price_or_keep_poly.comp next) (const none)).of_enc_eq (fun p => by
    by_cases ok : p.2 ≤ p.1.1.2
    · simp [quoteAfter,ok]
      rfl
    · simp [quoteAfter,ok])

attribute [local irreducible] quoteAfter

theorem quote_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat) × List Nat =>
    quote p.1.1 p.1.2 p.2) QPart OW :=
  (quote_after_poly.comp (((fst Context Ns).fst'.prod (snd Context Ns)).prod reserve_poly)).of_enc_eq
    (fun _ => rfl)

attribute [local irreducible] quote

private theorem option_queries_poly :
    ComputableInPolyTime (Option.toList (α := WeightedQuery)) OW Qs := by
  exact (optionElimWithInput (body := fun (_ : Option WeightedQuery) q => [q]) (id' (encIn := OW))
    (const (encOut := Qs) []) (cons' (snd OW W) (const []))).of_enc_eq (fun q => by cases q <;> rfl)

theorem plan_with_poly : ComputableInPolyTime (fun p : (WeightedQuery × Nat) × List (List Nat) =>
    planWith p.1.1 p.1.2 p.2) (encPair Context Rs) OQs := by
  let Z := encPair Context Rs
  let row := fst Z Ns
  let selected := quote_poly.comp (row.fst'.prod (snd Z Ns))
  let candidates := flatMapWithInput
    (f := fun (p : (WeightedQuery × Nat) × List (List Nat)) b => (quote p.1.1 p.1.2 b).toList)
    (snd Context Rs) (option_queries_poly.comp selected)
  let small := unary_le' ((length_list Ns).comp (snd Context Rs)) (const (encOut := U) 1)
  exact (small.ite (const none) ((optionSome Qs).comp candidates)).of_enc_eq (fun p => by
    by_cases few : p.2.length ≤ 1 <;> simp [planWith,few,List.filterMap_eq_flatMap_toList])

attribute [local irreducible] blocks totalCost planWith

theorem plan_poly : ComputableInPolyTime plan W OQs := by
  let graph := (fst (encPair Es Es) N).fst'
  let input := ((id' (encIn := W)).prod total_cost_poly).prod (blocks_poly.comp graph)
  exact (plan_with_poly.comp input).of_enc_eq (fun _ => rfl)

def finish (queries : List WeightedQuery) : Option Bool :=
  if queries.any (fun q => q.1.1.isEmpty) then some true
  else
    match queries with
    | [] => some false
    | [query] => LeafCredit.solve query
    | _ => none

theorem finish_exact {queries : List WeightedQuery} {b : Bool} (answer : finish queries = some b) :
    b = true ↔ ∃ q ∈ queries, weightedWithin q := by
  by_cases early : queries.any (fun q => q.1.1.isEmpty) = true
  · have yes : true = b := by simpa [finish,early] using answer
    subst b
    obtain ⟨q,mem,empty⟩ := List.any_eq_true.mp early
    exact ⟨fun _ => ⟨q,mem,empty_within (List.isEmpty_iff.mp empty)⟩,fun _ => rfl⟩
  · cases queries with
    | nil =>
      have no : false = b := by simpa [finish] using answer
      subst b
      simp
    | cons first tail =>
      cases tail with
      | nil =>
        have checked : LeafCredit.solve first = some b := by simpa [finish,early] using answer
        exact (LeafCredit.solve_exact checked).trans (by simp)
      | cons next rest => simp [finish,early] at answer

theorem finish_poly : ComputableInPolyTime finish Qs OB := by
  let graph := (snd Qs W).fst'.fst'
  let yes := anyWithInput (test := fun (_ : List WeightedQuery) q => q.1.1.isEmpty) id'
    ((listIsEmpty' E).comp graph)
  let alone := decide_eq' (length_list W) (const (encOut := U) 1)
  let only := optionElimWithInput (body := fun (_ : List WeightedQuery) q => LeafCredit.solve q)
    (ComputableInPolyTime.head? W) (const none) (LeafCredit.solve_poly.comp (snd Qs W))
  let no := (listIsEmpty' W).ite (const (some false)) (alone.ite only (const none))
  exact (yes.ite (const (some true)) no).of_enc_eq (fun queries => by
    by_cases early : queries.any (fun q => q.1.1.isEmpty) = true
    · simp [finish,early]
    · cases queries with
      | nil => simp [finish]
      | cons first tail => cases tail <;> simp [finish,early])

def solve (q : WeightedQuery) : Option Bool := (plan q).bind finish

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : plan q with
  | none => simp [solve,found] at answer
  | some ps =>
    have hit : finish ps = some b := by simpa [solve,found] using answer
    exact (finish_exact hit).trans (plan_exact found)

theorem solve_poly : ComputableInPolyTime solve W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) qs => finish qs) plan_poly
    (const none) (finish_poly.comp (snd W Qs))).of_enc_eq
    (fun q => by cases found : plan q <;> simp [solve,found])

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => IndependentJoin.portfolio width q)

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (answer : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : solve q with
  | none => exact IndependentJoin.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : IndependentJoin.portfolio width q = some b) : portfolio width q = some b := by
  cases found : solve q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (IndependentJoin.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (IndependentJoin.portfolio_poly width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin
