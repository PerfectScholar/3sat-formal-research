import ResidualProbeSharedSeedPairCoverSeparatorBranchNative
import ResidualScopeExteriorBranchNative

/-! A guarded variable-width search feeds the same cached weighted cover replay. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness

open Cslib.Logic.PL Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope (paint interior interiorWidth interior_exact interior_poly)
open CoverSeparator (Plan Checked admitted stateCost cacheAt remaining screen)
open CoverPlateau (LocalMin score listScore minFold)
open TwinQuotient (WeightedQuery weightedWithin)

private theorem interior_selection {budget : Nat} {s chosen : List Nat}
    (fits : 2^s.length ≤ budget) (unique : s.Nodup) :
    chosen ∈ interior budget s ↔ chosen.Sublist s := by
  constructor
  · intro h
    obtain ⟨bits,inside,rfl⟩ := List.mem_map.mp h
    have size : bits.length = s.length := by
      simpa [interiorWidth,fits] using (mem_enumList.mp inside)
    have sub : ((s.zip bits).filter Prod.snd).Sublist (s.zip bits) := List.filter_sublist
    have project := sub.map Prod.fst
    rw [List.map_fst_zip (le_of_eq size.symm)] at project
    exact project
  · intro h
    have same : s.filter chosen.contains = chosen := by
      have filters := h.filter chosen.contains
      have own : chosen.filter chosen.contains = chosen :=
        List.filter_eq_self.mpr (fun _ hx => List.contains_iff_mem.mpr hx)
      rw [own] at filters
      have bound := (unique.filter chosen.contains).length_le_of_subset
        (fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
      exact (filters.eq_of_length_le bound).symm
    rw [← same]
    exact interior_exact fits chosen.contains

private theorem minFold_congr {xs ys : List Nat} (same : ∀ z, z ∈ xs ↔ z ∈ ys) (start : Nat) :
    minFold xs start = minFold ys start := by
  obtain ⟨inA,leastA⟩ := CoverPlateau.minFold_spec xs start
  obtain ⟨inB,leastB⟩ := CoverPlateau.minFold_spec ys start
  apply Nat.le_antisymm
  · exact leastA _ ((List.mem_cons.mp inB).elim (fun eq => List.mem_cons.mpr (.inl eq))
      (fun hx => List.mem_cons_of_mem _ ((same _).mpr hx)))
  · exact leastB _ ((List.mem_cons.mp inA).elim (fun eq => List.mem_cons.mpr (.inl eq))
      (fun hx => List.mem_cons_of_mem _ ((same _).mp hx)))

def guardedPrices (budget : Nat) (q : WeightedQuery) (p : Plan) : List Nat :=
  ((interior budget p.1.1).filter (admitted p [])).map (stateCost q p [])

def replayUnder (q : WeightedQuery) (region : List Nat) (p : Plan) : Nat :=
  minFold (guardedPrices (region.length+1) q p) (listScore q.1.2 region.dedup)

theorem guardedReplay_agrees {budget width cap : Nat} {q : WeightedQuery} {region : List Nat} {p : Plan}
    (checked : Checked q region width cap p) (fits : 2^p.1.1.length ≤ budget) :
    minFold (guardedPrices budget q p) (listScore q.1.2 region.dedup) =
      CoverSeparator.replay width q region p [] := by
  unfold CoverSeparator.replay
  apply minFold_congr
  intro cost
  simp only [guardedPrices,CoverSeparator.statePrices,List.mem_map,List.mem_filter,
    interior_selection fits checked.unique,Pendant.alternatives_complete checked.widthOK,List.mem_sublists']

theorem replay_agrees {width cap : Nat} {q : WeightedQuery} {region : List Nat} {p : Plan}
    (checked : Checked q region width cap p) (fits : 2^p.1.1.length ≤ region.length+1) :
    replayUnder q region p = CoverSeparator.replay width q region p [] :=
  guardedReplay_agrees checked fits

abbrev WeightedInput := WeightedQuery × Nat

def cutQuery (input : WeightedInput) : Query := ((input.1.1.1,vertices input.1.1.1),input.2)

def planFrom (cap : Nat) (input : WeightedInput) : Option Plan :=
  (boundedFind cap (cutQuery input)).elim none (cacheAt cap input.1 (vertices input.1.1.1))

def boundedSolve (cap : Nat) (input : WeightedInput) : Option Bool :=
  (planFrom cap input).map fun p => decide (replayUnder input.1 (vertices input.1.1.1) p ≤ input.1.2)

theorem boundedFind_some {cap : Nat} {p : Query} {cut : List Nat}
    (found : boundedFind cap p = some cut) :
    permitted p = true ∧ cut ⊆ p.1.2 ∧ cut.length ≤ p.2 ∧ CoverSeparator.screen cap p.1.1 p.1.2 cut = true := by
  unfold boundedFind at found
  split at found <;> rename_i h
  · rw [safeWidth,ite_eq_left h] at found
    exact ⟨h,find_some found⟩
  · contradiction

private theorem planFrom_checked {cap : Nat} {input : WeightedInput} {p : Plan}
    (h : planFrom cap input = some p) :
    Checked input.1 (vertices input.1.1.1) input.2 cap p ∧ 2^p.1.1.length ≤ (vertices input.1.1.1).length+1 := by
  let region := vertices input.1.1.1
  cases result : boundedFind cap (cutQuery input) with
  | none => simp [planFrom,result] at h
  | some cut =>
    obtain ⟨perm,inside,size,_⟩ := boundedFind_some result
    have prepared : cacheAt cap input.1 region cut = some p := by simpa [planFrom,result,region] using h
    cases cached : CoverAdditive.compile cap input.1 (remaining region cut.dedup) with
    | none => simp [CoverSeparator.cacheAt,cached] at prepared
    | some factors =>
      have eq : ((cut.dedup,CoverSeparator.retained input.1.1.1 region cut.dedup),factors) = p := by
        simpa [CoverSeparator.cacheAt,cached] using prepared
      have fit : cut.dedup.length ≤ input.2 := (List.dedup_sublist cut).length_le.trans size
      have bound : 2^input.2 ≤ region.length+1 := of_decide_eq_true perm
      have limit : 2^cut.dedup.length ≤ region.length+1 :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) fit).trans bound
      rw [← eq]
      exact ⟨⟨fun _ x => inside (List.mem_dedup.mp x),List.nodup_dedup _,fit,rfl,cached⟩,limit⟩

private theorem planFrom_isSome (cap : Nat) (input : WeightedInput) :
    (planFrom cap input).isSome = (boundedFind cap (cutQuery input)).isSome := by
  cases result : boundedFind cap (cutQuery input) with
  | none => simp [planFrom,result]
  | some cut =>
    have ok := (boundedFind_some result).2.2.2
    unfold planFrom
    rw [result]
    change (cacheAt cap input.1 (vertices input.1.1.1) cut).isSome = true
    rw [CoverSeparator.cacheAt_screen]
    exact ok

theorem boundedSolve_none {cap : Nat} {input : WeightedInput} (ready : permitted (cutQuery input) = true) :
    boundedSolve cap input = none ↔
      ∀ cut ⊆ vertices input.1.1.1, cut.length ≤ input.2 →
        CoverSeparator.screen cap input.1.1.1 (vertices input.1.1.1) cut = false := by
  have empty : ∀ {α : Type} (value : Option α), value.isSome = false ↔ value = none := by
    intro α value
    cases value <;> simp
  rw [boundedSolve,Option.map_eq_none_iff,← empty,planFrom_isSome,empty,boundedFind_correct ready]
  rfl

private theorem whole_min_exact {q : WeightedQuery} {cost : Nat}
    (best : LocalMin q.1.1 q.1.2 (vertices q.1.1)
      (CoverPlateau.demand q.1.1 (vertices q.1.1) ∅) cost) :
    cost ≤ q.2 ↔ weightedWithin q := by
  have same (s : Finset Nat) :
      edgeCover (CoverPlateau.inner q.1.1 (vertices q.1.1)) s ↔ edgeCover q.1.1 s := by
    constructor
    · intro cover e he
      exact cover e (CoverPlateau.mem_inner.mpr
        ⟨he,vertices_iff.mpr ⟨e,he,.inl rfl⟩,vertices_iff.mpr ⟨e,he,.inr rfl⟩⟩)
    · intro cover e he
      exact cover e (CoverPlateau.mem_inner.mp he).1
  constructor
  · intro budget
    obtain ⟨s,hit,pay⟩ := best.exists_cover
    refine ⟨s,(same s).mp hit.2.2,?_⟩
    change score q.1.2 s ≤ q.2
    rwa [pay]
  · rintro ⟨s,hit,limit⟩
    let chosen := s ∩ (vertices q.1.1).toFinset
    have cover : edgeCover q.1.1 chosen := by
      intro e he
      exact (hit e he).imp
        (fun a => Finset.mem_inter.mpr ⟨a,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun b => Finset.mem_inter.mpr ⟨b,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have none : CoverPlateau.demand q.1.1 (vertices q.1.1) ∅ ⊆ chosen := by
      intro x xh
      obtain ⟨_,z,hz,_,_⟩ := CoverPlateau.mem_demand.mp xh
      exact ((CoverPlateau.mem_ports.mp hz).1 (List.mem_filter.mp hz).1).elim
    have small : CoverPlateau.score q.1.2 chosen ≤ CoverPlateau.score q.1.2 s :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_left
    exact (best.lower chosen ⟨Finset.inter_subset_right,none,(same chosen).mpr cover⟩).trans (small.trans limit)

theorem guardedWhole_exact {budget width cap : Nat} {q : WeightedQuery} {p : Plan}
    (checked : Checked q (vertices q.1.1) width cap p) (fits : 2^p.1.1.length ≤ budget) :
    minFold (guardedPrices budget q p) (listScore q.1.2 (vertices q.1.1).dedup) ≤ q.2 ↔
      weightedWithin q := by
  rw [guardedReplay_agrees checked fits]
  exact whole_min_exact (CoverSeparator.replay_exact (o := []) checked
    (show Disjoint ([] : List Nat).toFinset (vertices q.1.1).toFinset by simp))

theorem boundedSolve_exact {cap : Nat} {input : WeightedInput} {answer : Bool}
    (h : boundedSolve cap input = some answer) : answer = true ↔ weightedWithin input.1 := by
  cases plan : planFrom cap input with
  | none => simp [boundedSolve,plan] at h
  | some p =>
    have eq : decide (replayUnder input.1 (vertices input.1.1.1) p ≤ input.1.2) = answer := by
      simpa [boundedSolve,plan] using h
    obtain ⟨checked,bound⟩ := planFrom_checked plan
    rw [← eq,decide_eq_true_eq]
    exact guardedWhole_exact checked bound

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev W := encPair (encPair Es Es) N
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev Input := encPair W U
private abbrev CostData := encPair U (encPair W P)
private abbrev Replay := encPair (encPair W Ns) P

theorem guardedPrices_poly : ComputableInPolyTime (fun p : Nat × (WeightedQuery × Plan) =>
    guardedPrices p.1 p.2.1 p.2.2) CostData Ns := by
  let ctx := fst CostData Ns
  let w := snd CostData Ns
  let options := interior_poly.comp ((fst U (encPair W P)).prod (snd U (encPair W P)).snd'.fst'.fst')
  have admitted := CoverSeparator.admitted_poly.comp
    ((ctx.snd'.snd'.prod (const (encOut := Ns) [])).prod w)
  have accepted := filterWithInput (test := fun (p : Nat × (WeightedQuery × Plan)) selected =>
    CoverSeparator.admitted p.2.2 [] selected) options admitted
  have price := CoverSeparator.stateCost_poly.comp
    ((ctx.snd'.prod (const (encOut := Ns) [])).prod w)
  exact mapWithInput (f := fun (p : Nat × (WeightedQuery × Plan)) selected =>
    stateCost p.2.1 p.2.2 [] selected) accepted price

attribute [local irreducible] guardedPrices

theorem replayUnder_poly :
    ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × Plan => replayUnder p.1.1 p.1.2 p.2) Replay N := by
  let ctx := fst (encPair W Ns) P
  let plan := snd (encPair W Ns) P
  let q := ctx.fst'
  let region := ctx.snd'
  have cap := unary_add' ((length_list N).comp region) (const 1)
  have offers := guardedPrices_poly.comp (cap.prod (q.prod plan))
  have chosen := (AutarkyProfile.dedup_poly N).comp region
  have fallback := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod chosen)
  exact CoverPlateau.minFold_poly.comp (offers.prod fallback)

private theorem cutQuery_poly : ComputableInPolyTime cutQuery Input (encPair (encPair Es Ns) U) := by
  let q := fst W U
  let g := q.fst'.fst'
  exact (g.prod (vertices_poly.comp g)).prod (snd W U)

theorem planFrom_poly (cap : Nat) : ComputableInPolyTime (planFrom cap) Input (encOption P) := by
  let ctx := fst Input Ns
  let q := ctx.fst'
  let region := vertices_poly.comp q.fst'.fst'
  have cut := (boundedFind_poly cap).comp cutQuery_poly
  have plan := (CoverSeparator.cacheAt_poly cap).comp ((q.prod region).prod (snd Input Ns))
  exact optionElimWithInput (body := fun (t : WeightedInput) cut => cacheAt cap t.1 (vertices t.1.1.1) cut)
    cut (const none) plan

attribute [local irreducible] replayUnder planFrom

theorem boundedSolve_poly (cap : Nat) : ComputableInPolyTime (boundedSolve cap) Input (encOption B) := by
  let p := fst Input P
  let q := p.fst'
  let region := vertices_poly.comp q.fst'.fst'
  have cost := replayUnder_poly.comp ((q.prod region).prod (snd Input P))
  exact optionMapWithInput (f := fun (p : WeightedInput) plan =>
    decide (replayUnder p.1 (vertices p.1.1.1) plan ≤ p.1.2))
    (planFrom_poly cap) (binary_le' cost q.snd')

def widthAt (n : Nat) : Nat :=
  ((List.range (n+2)).find? fun w => decide (n+1 < 2^w)).getD 1 - 1

theorem widthAt_policy (n w : Nat) : w ≤ widthAt n ↔ 2^w ≤ n+1 := by
  let levels := List.range (n+2)
  cases chosen : levels.find? (fun k => decide (n+1 < 2^k)) with
  | none =>
    have witness : n+1 ∈ levels := List.mem_range.mpr (by omega)
    exact ((List.find?_eq_none.mp chosen (n+1) witness) (decide_eq_true Nat.lt_two_pow_self)).elim
  | some stop =>
    obtain ⟨failed,i,_,eq,prior⟩ := List.find?_eq_some_iff_getElem.mp chosen
    have index : i = stop := by simpa [levels] using eq
    subst i
    have tooFar : n+1 < 2^stop := of_decide_eq_true failed
    have positive : 0 < stop := by
      by_contra! no
      have zero : stop = 0 := by omega
      simp [zero] at tooFar
    have before : stop-1 < stop := by omega
    have passes : ¬ n+1 < 2^(stop-1) := by simpa [levels] using prior (stop-1) before
    have width : widthAt n = stop-1 := by
      change (levels.find? (fun k => decide (n+1 < 2^k))).getD 1 - 1 = stop-1
      rw [chosen]
      rfl
    rw [width]
    constructor
    · intro h
      exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.le_of_not_gt passes)
    · intro h
      by_contra! later
      have less : stop ≤ w := by omega
      exact (Nat.not_lt_of_ge h) (tooFar.trans_le (Nat.pow_le_pow_right (by decide) less))

theorem widthAt_poly : ComputableInPolyTime widthAt U U := by
  let n := fst U U
  let w := snd U U
  have sizes := range.comp (unary_add' (id' (encIn := U)) (const 2))
  have failure := binary_lt' (unary_to_binary.comp (unary_add' n (const 1))) (binary_two_pow.comp w)
  have first := findWithInput (test := fun (n w : Nat) => decide (n+1 < 2^w)) sizes failure
  exact unary_sub' (optionGetDWithInput first (const 1)) (const 1)

def run (cap : Nat) (q : WeightedQuery) : Option Bool :=
  boundedSolve cap (q,widthAt (vertices q.1.1).length)

theorem run_exact {cap : Nat} {q : WeightedQuery} {answer : Bool} (h : run cap q = some answer) :
    answer = true ↔ weightedWithin q := boundedSolve_exact h

theorem run_none {cap : Nat} {q : WeightedQuery} :
    run cap q = none ↔ ∀ cut ⊆ vertices q.1.1, 2^cut.length ≤ (vertices q.1.1).length+1 →
      screen cap q.1.1 (vertices q.1.1) cut = false := by
  let n := (vertices q.1.1).length
  let t : WeightedInput := (q,widthAt n)
  have permit : permitted (cutQuery t) = true := decide_eq_true ((widthAt_policy n _).mp le_rfl)
  change boundedSolve cap t = none ↔ _
  rw [boundedSolve_none permit]
  change (∀ cut ⊆ vertices q.1.1, cut.length ≤ widthAt n →
      screen cap q.1.1 (vertices q.1.1) cut = false) ↔ _
  simp only [widthAt_policy,n]

attribute [local irreducible] boundedSolve widthAt

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) W (encOption B) := by
  have graph := (fst (encPair Es Es) N).fst'
  have size := (length_list N).comp (vertices_poly.comp graph)
  exact ((boundedSolve_poly cap).comp (id'.prod (widthAt_poly.comp size))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness
