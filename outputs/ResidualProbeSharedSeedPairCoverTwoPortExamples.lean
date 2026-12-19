import ResidualProbeSharedSeedPairCoverTwoPortEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Examples

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (score LocalMin)

private def names : List Nat := [1,2,4,3,5]
private def internal : Edges := [(1,2),(1,3),(2,3),(3,4),(3,5)]
private def exterior : Edges := [(10,11),(10,12),(11,12)]
private def graph (separate : Bool) : Edges :=
  internal ++ [(10,1),(11,if separate then 2 else 1)] ++ exterior
private def weights : Edges := [(1,3),(2,1),(3,0),(4,0),(5,0),(10,2),(11,8),(12,2)]
private def query (separate : Bool) (budget : Nat) : WeightedQuery := ((graph separate,weights),budget)
private def table (separate : Bool) : Prices := if separate then (1,3,1,4) else (1,3,3,3)
private def expected (separate : Bool) : Offer := ((names,(10,11)),(1,2,4,3),table separate)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

private theorem inside (separate : Bool) : CoverPlateau.inner (graph separate) names = internal := by
  cases separate <;> decide +kernel

private theorem reached (separate : Bool) : CoverPlateau.ports (graph separate) names = [10,11] := by
  cases separate <;> decide +kernel

private theorem known_minima (separate : Bool) :
    LocalMin (graph separate) weights names ∅ 1 ∧
    LocalMin (graph separate) weights names {1} 3 ∧
    LocalMin (graph separate) weights names {2} 1 ∧
    LocalMin (graph separate) weights names {1,2} 4 := by
  have lw : score weights ({1} : Finset Nat) = 3 := by decide +kernel
  have rw : score weights ({2} : Finset Nat) = 1 := by decide +kernel
  have bw : score weights ({1,2} : Finset Nat) = 4 := by decide +kernel
  have lc : score weights ({1,3} : Finset Nat) = 3 := by decide +kernel
  have rc : score weights ({2,3} : Finset Nat) = 1 := by decide +kernel
  have bc : score weights ({1,2,3} : Finset Nat) = 4 := by decide +kernel
  have lin : ({1,3} : Finset Nat) ⊆ names.toFinset := by decide +kernel
  have rin : ({2,3} : Finset Nat) ⊆ names.toFinset := by decide +kernel
  have bin : ({1,2,3} : Finset Nat) ⊆ names.toFinset := by decide +kernel
  have lhit : edgeCover internal ({1,3} : Finset Nat) := by
    intro e he
    simp [internal] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have rhit : edgeCover internal ({2,3} : Finset Nat) := by
    intro e he
    simp [internal] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have bhit : edgeCover internal ({1,2,3} : Finset Nat) := by
    intro e he
    simp [internal] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have lower {a s : Finset Nat} {c : Nat} (eq : score weights a = c) (sub : a ⊆ s) :
      c ≤ score weights s := eq ▸ Finset.sum_le_sum_of_subset sub
  rw [← inside separate] at lhit rhit bhit
  refine ⟨⟨⟨{2,3},⟨rin,Finset.empty_subset _,rhit⟩,rc⟩,?_⟩,
    ⟨⟨{1,3},⟨lin,by decide +kernel,lhit⟩,lc⟩,fun _ h => lower lw h.2.1⟩,
    ⟨⟨{2,3},⟨rin,by decide +kernel,rhit⟩,rc⟩,fun _ h => lower rw h.2.1⟩,
    ⟨⟨{1,2,3},⟨bin,by decide +kernel,bhit⟩,bc⟩,fun _ h => lower bw h.2.1⟩⟩
  intro s h
  rcases h.2.2 (1,2) (by rw [inside]; simp [internal]) with first | second
  · exact (show 1 ≤ 3 by decide).trans (lower lw (Finset.singleton_subset_iff.mpr first))
  · exact lower rw (Finset.singleton_subset_iff.mpr second)

private def required (separate x y : Bool) : Finset Nat :=
  if x then (if y && separate then {1,2} else {1})
  else if y then (if separate then {2} else {1}) else ∅

private theorem observed_profile (separate : Bool) :
    Profile (graph separate) weights names 10 11 (table separate) := by
  intro x y
  have mask : (pins (graph separate) names 10 11 x y).toFinset = required separate x y := by
    cases separate <;> cases x <;> cases y <;> decide +kernel
  rw [mask]
  obtain ⟨base,left,right,both⟩ := known_minima separate
  cases separate <;> cases x <;> cases y
  all_goals first | exact base | exact left | exact right | exact both

private theorem same_profile {g w : Edges} {xs : List Nat} {u v : Nat} {a b : Prices}
    (first : Profile g w xs u v a) (second : Profile g w xs u v b) : a = b := by
  have equal (x y : Bool) : atMask a x y = atMask b x y := by
    obtain ⟨s,hs,cs⟩ := (first x y).exists_cover
    obtain ⟨t,ht,ct⟩ := (second x y).exists_cover
    exact Nat.le_antisymm (ct ▸ (first x y).lower t ht) (cs ▸ (second x y).lower s hs)
  exact Prod.ext (equal false false) (Prod.ext (equal true false)
    (Prod.ext (equal false true) (equal true true)))

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem compiler_available : ∃ plan, RookNestedCut.compile internal = some plan := by
  have left : Pivot.drop internal [3] = [(1,2)] := by decide +kernel
  let layout : RookLayout.Layout := [(1,(0,0)),(2,(0,1))]
  have checked : RookLayout.check (Pivot.drop internal [3]) layout = true := by
    rw [left]
    decide +kernel
  have fits : RookLayout.FitsLayout (Pivot.drop internal [3]) layout :=
    ⟨(RookLayout.check_good checked).1,(RookLayout.check_good checked).2.1,
      fun _ h => RookLayout.checked_input checked h,
      fun _ a _ b c => RookLayout.checked_conflict checked a b c⟩
  have candidate : [3] ∈ RookCliqueCut.cuts internal := by
    have vertex : 3 ∈ vertices internal := by decide +kernel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem vertex))
  have clique : RookCliqueCut.clique internal [3] = true := by decide +kernel
  have compiled : ∃ record, RookNestedCut.compileOne internal = some record := by
    cases found : RookNestedCut.compileOne internal with
    | none =>
      have missing := List.findSome?_eq_none_iff.mp found [3] candidate
      have available := RookCliqueCut.prepare_available fits
      cases cut : RookCliqueCut.prepare (Pivot.drop internal [3]) with
      | none => simp [cut] at available
      | some cs => simp [RookNestedCut.offer,clique,cut] at missing
    | some quote => exact ⟨quote,rfl⟩
  obtain ⟨record,quote⟩ := compiled
  have groups : Components.split internal = [internal] := by decide +kernel
  exact ⟨[record],by simp [RookNestedCut.compile,groups,quote,RookNestedCut.pack]⟩

theorem both_price_signs (separate : Bool) (budget : Nat) :
    summarize (query separate budget) (10,11) names = some (expected separate) := by
  obtain ⟨ps,built⟩ := compiler_available
  have plan : RookNestedCut.compile (CoverPlateau.inner (graph separate) names) = some ps := by
    rw [inside,built]
  have equal : fromPlan (graph separate) weights names 10 11 ps = table separate :=
    same_profile (from_plan_exact 10 11 plan) (observed_profile separate)
  change summarize (((graph separate,weights),budget) : WeightedQuery) (10,11) names = _
  have guard : ((CoverPlateau.ports (graph separate) names == [10,11]) &&
      decide (4 < names.length) && (names == names.dedup)) = true := by
    cases separate <;> decide +kernel
  simp only [summarize,guard,ite_true,plan,Option.map_some,Option.some.injEq]
  change ((names,(10,11)),(1,2,4,3),fromPlan (graph separate) weights names 10 11 ps) = expected separate
  exact congrArg (fun t => ((names,(10,11)),(1,2,4,3),t)) equal

attribute [local irreducible] discover atLeft atPorts summarize regions

theorem automatic_offer (separate : Bool) (budget : Nat) :
    atPorts (query separate budget) (10,11) = some (expected separate) ∧
    (discover (query separate budget)).isSome = true := by
  have chunks : regions (graph separate) (10,11) = [names,[12]] := by
    unfold regions
    cases separate <;> decide +kernel
  have parts : regions (query separate budget).1.1 (10,11) = [names,[12]] := chunks
  have first : atPorts (query separate budget) (10,11) = some (expected separate) := by
    unfold atPorts
    rw [parts]
    simp only [List.findSome?_cons,both_price_signs]
  refine ⟨first,Option.isSome_iff_ne_none.mpr ?_⟩
  intro absent
  unfold discover at absent
  have left : 10 ∈ vertices (graph separate) := by cases separate <;> decide +kernel
  have right : 11 ∈ vertices (graph separate) := by cases separate <;> decide +kernel
  have empty : atLeft (query separate budget) 10 = none :=
    List.findSome?_eq_none_iff.mp absent 10 left
  unfold atLeft at empty
  have missing : atPorts (query separate budget) (10,11) = none :=
    List.findSome?_eq_none_iff.mp empty 11 right
  exact Option.some_ne_none _ (first.symm.trans missing)

theorem uses_distinct_interactions : (code (table true)).series = true ∧
    (code (table false)).series = false := by decide +kernel

theorem old_one_port_refuses (separate : Bool) (budget : Nat) :
    PendantCredit.summarize (query separate budget) 10 names = none ∧
    PendantCredit.summarize (query separate budget) 11 names = none := by
  constructor <;> apply PendantCredit.summarize_none.mpr <;> apply Or.inl <;>
    change CoverPlateau.ports (graph separate) names ≠ _ <;> rw [reached] <;> decide

private def after (separate : Bool) (budget : Nat) : WeightedQuery :=
  contract (query separate budget) names 10 11 (1,2,4,3) (table separate)

private def cheapest (separate : Bool) : Nat := if separate then 5 else 7

private theorem reference_lower_and_upper (separate : Bool) (budget : Nat) :
    weightedWithin (query separate budget) ↔ cheapest separate ≤ budget := by
  let endpoint := if separate then 2 else 1
  let chosen : Finset Nat := {endpoint,3,10,12}
  let forced : Finset Nat := {endpoint,10,12}
  have chosenCost : score weights chosen = cheapest separate := by
    cases separate <;> decide +kernel
  have forcedCost : score weights forced = cheapest separate := by
    cases separate <;> decide +kernel
  have highCost : score weights ({11} : Finset Nat) = 8 := by decide +kernel
  have check : (graph separate).all (fun e => decide (e.1 ∈ chosen ∨ e.2 ∈ chosen)) = true := by
    cases separate <;> decide +kernel
  have firstLink : (10,11) ∈ graph separate := by cases separate <;> decide +kernel
  have secondLink : (11,12) ∈ graph separate := by cases separate <;> decide +kernel
  have thirdLink : (11,endpoint) ∈ graph separate := by cases separate <;> decide +kernel
  constructor
  · rintro ⟨s,hit,total⟩
    change score weights s ≤ budget at total
    by_cases high : 11 ∈ s
    · have compare : score weights ({11} : Finset Nat) ≤ score weights s :=
        Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr high)
      rw [highCost] at compare
      have small : cheapest separate ≤ 8 := by cases separate <;> decide
      exact small.trans (compare.trans total)
    · have first := (hit (10,11) firstLink).resolve_right high
      have second := (hit (11,12) secondLink).resolve_left high
      have third := (hit (11,endpoint) thirdLink).resolve_left high
      have sub : forced ⊆ s := by
        intro x hx
        simp only [forced,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact third
        · exact first
        · exact second
      have compare : score weights forced ≤ score weights s := Finset.sum_le_sum_of_subset sub
      rw [forcedCost] at compare
      exact compare.trans total
  · intro fits
    exact ⟨chosen,fun e he => of_decide_eq_true (List.all_eq_true.mp check e he),
      (Nat.le_of_eq chosenCost).trans fits⟩

private theorem reference_replacement (separate : Bool) (budget : Nat)
    (canPay : (code (table separate)).fixed ≤ budget) :
    weightedWithin (after separate budget) ↔ cheapest separate ≤ budget := by
  have valid : (Gadget.labels (1,2,4,3)).Nodup := by decide +kernel
  have slots : Gadget.labels (1,2,4,3) ⊆ names := by decide +kernel
  have replacement := contract_exact (q := query separate budget) (reached separate)
    valid slots (observed_profile separate)
  change weightedWithin (query separate budget) ↔ (code (table separate)).fixed ≤ budget ∧
    weightedWithin (after separate budget) at replacement
  have restored : weightedWithin (after separate budget) ↔ weightedWithin (query separate budget) :=
    ⟨fun yes => replacement.mpr ⟨canPay,yes⟩,fun yes => (replacement.mp yes).2⟩
  exact restored.trans (reference_lower_and_upper separate budget)

theorem separate_reference :
    weightedWithin (query true 5) ∧ weightedWithin (after true 5) ∧
    ¬ weightedWithin (query true 4) ∧ ¬ weightedWithin (after true 4) := by
  rw [reference_lower_and_upper true 5,reference_replacement true 5 (by decide),
    reference_lower_and_upper true 4,reference_replacement true 4 (by decide)]
  decide

theorem shared_reference :
    weightedWithin (query false 7) ∧ weightedWithin (after false 7) ∧
    ¬ weightedWithin (query false 6) ∧ ¬ weightedWithin (after false 6) := by
  rw [reference_lower_and_upper false 7,reference_replacement false 7 (by decide),
    reference_lower_and_upper false 6,reference_replacement false 6 (by decide)]
  decide

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Examples
