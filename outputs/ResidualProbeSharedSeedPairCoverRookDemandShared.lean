import ResidualProbeSharedSeedPairCoverRookDemandQuotient

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared

open CoverPlateau (listScore minFold minFold_spec)
open TwinQuotient (WeightedQuery weightedWithin)
open RookNestedCut (CoverInput Plan replay)
open RookCliqueCut (choices clique cuts outside paid loopFree)
open RookComponentPrice (fullPrice)
open RookDemandQuotient (key key_mem compact)

abbrev DemandRow := RookDemandQuotient.Row
abbrev DemandTable := RookDemandQuotient.Table

theorem drop_key (g : Edges) (required : List Nat) :
    Pivot.drop g (key (vertices g) required) = Pivot.drop g required := by
  unfold Pivot.drop
  apply List.filter_congr
  intro e he
  have same (x : Nat) (active : x ∈ vertices g) :
      (key (vertices g) required).contains x = required.contains x := by
    apply Bool.eq_iff_iff.mpr
    simp [key_mem,active]
  rw [same e.1 (vertices_iff.mpr ⟨e,he,.inl rfl⟩),
    same e.2 (vertices_iff.mpr ⟨e,he,.inr rfl⟩)]

theorem replay_key {g : Edges} {ps : Plan} (built : RookNestedCut.compile g = some ps) (weights : Edges) (required : List Nat) :
    replay ps weights (key (vertices g) required) = replay ps weights required := by
  have compare (budget : Nat) : replay ps weights (key (vertices g) required) ≤ budget ↔
      replay ps weights required ≤ budget := by
    have first := RookNestedCut.replay_exact built weights (key (vertices g) required) budget
    rw [drop_key] at first
    exact first.trans (RookNestedCut.replay_exact built weights required budget).symm
  exact Nat.le_antisymm ((compare _).mpr (Nat.le_refl _)) ((compare _).mp (Nat.le_refl _))

def charge (p : CoverInput) (cut : List Nat) (omitted : Option Nat) : DemandRow :=
  let required := outside p.1 cut omitted
  (required,listScore p.2 (paid cut required omitted))

def raw (p : CoverInput) (cut : List Nat) : DemandTable :=
  ((choices cut).filter (loopFree p.1)).map (charge p cut)

def visible (g : Edges) (cut : List Nat) : List Nat := vertices (Pivot.drop g cut)

def offers (p : CoverInput) (cut : List Nat) : DemandTable := compact (visible p.1 cut) (raw p cut)

def settle (ps : Plan) (weights : Edges) (rows : DemandTable) (fallback : Nat) : Nat :=
  minFold (rows.map fun r => r.2 + replay ps weights r.1) fallback

def atCut (p : CoverInput) (cut : List Nat) (ps : Plan) : Nat :=
  settle ps p.2 (offers p cut) (fullPrice p)

private theorem fold_le (values : List Nat) (fallback budget : Nat) :
    minFold values fallback ≤ budget ↔ fallback ≤ budget ∨ ∃ n ∈ values, n ≤ budget := by
  obtain ⟨witness,lowest⟩ := minFold_spec values fallback
  constructor
  · intro h
    rcases List.mem_cons.mp witness with full | somePrice
    · exact .inl (full.symm ▸ h)
    · exact .inr ⟨_,somePrice,h⟩
  · rintro (fromFallback | ⟨n,listed,within⟩)
    · exact (lowest _ (List.mem_cons_self ..)).trans fromFallback
    · exact (lowest _ (List.mem_cons_of_mem _ listed)).trans within

private theorem settle_le (ps : Plan) (weights : Edges) (rows : DemandTable) (fallback budget : Nat) :
    settle ps weights rows fallback ≤ budget ↔
    fallback ≤ budget ∨ ∃ r ∈ rows, r.2 + replay ps weights r.1 ≤ budget := by
  rw [settle,fold_le]
  simp only [List.mem_map]
  constructor
  · rintro (full | ⟨_,⟨r,hr,rfl⟩,enough⟩)
    · exact .inl full
    · exact .inr ⟨r,hr,enough⟩
  · rintro (full | ⟨r,hr,enough⟩)
    · exact .inl full
    · exact .inr ⟨_,⟨r,hr,rfl⟩,enough⟩

private theorem priced_normal (p : CoverInput) (cut : List Nat) (ps : Plan)
    (built : RookNestedCut.compile (Pivot.drop p.1 cut) = some ps) (budget : Nat) :
    (∃ r ∈ RookDemandQuotient.normalize (visible p.1 cut) (raw p cut), r.2 + replay ps p.2 r.1 ≤ budget) ↔
      ∃ omitted ∈ choices cut, loopFree p.1 omitted = true ∧
        RookNestedCut.branchPrice p cut ps omitted ≤ budget := by
  have payment (omitted : Option Nat) (legal : loopFree p.1 omitted = true) :
      (charge p cut omitted).2 + replay ps p.2 (key (visible p.1 cut) (charge p cut omitted).1) =
        RookNestedCut.branchPrice p cut ps omitted := by
    have share := replay_key built p.2 (outside p.1 cut omitted)
    simp only [charge,visible,RookNestedCut.branchPrice,legal,ite_true,share]
  constructor
  · rintro ⟨r,member,price⟩
    obtain ⟨rawRow,rawUsed,rfl⟩ := List.mem_map.mp member
    obtain ⟨omitted,possible,rfl⟩ := List.mem_map.mp rawUsed
    obtain ⟨listed,legal⟩ := List.mem_filter.mp possible
    exact ⟨omitted,listed,legal,(payment omitted legal) ▸ price⟩
  · rintro ⟨omitted,listed,legal,price⟩
    have rawUsed : charge p cut omitted ∈ raw p cut := List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,legal⟩)
    exact ⟨_,List.mem_map_of_mem rawUsed,(payment omitted legal).symm ▸ price⟩

theorem at_cut_eq {p : CoverInput} {cut : List Nat} {ps : Plan}
    (built : RookNestedCut.compile (Pivot.drop p.1 cut) = some ps) :
    atCut p cut ps = RookNestedCut.atCut p cut ps := by
  let rows := RookDemandQuotient.normalize (visible p.1 cut) (raw p cut)
  have same (budget : Nat) : atCut p cut ps ≤ budget ↔ RookNestedCut.atCut p cut ps ≤ budget := by
    rw [atCut,settle_le,RookNestedCut.atCut,fold_le]
    have grouped : (∃ r ∈ offers p cut, r.2 + replay ps p.2 r.1 ≤ budget) ↔
        ∃ r ∈ rows, r.2 + replay ps p.2 r.1 ≤ budget :=
      ⟨RookDemandQuotient.terminal_cheaper (RookDemandQuotient.merge_reverse rows) (replay ps p.2),
       RookDemandQuotient.terminal_cheaper (RookDemandQuotient.merge_cheaper rows) (replay ps p.2)⟩
    rw [grouped,priced_normal p cut ps built]
    constructor
    · rintro (fallback | ⟨omitted,listed,_,enough⟩)
      · exact .inl fallback
      · exact .inr ⟨_,List.mem_map_of_mem listed,enough⟩
    · rintro (fallback | ⟨_,seen,enough⟩)
      · exact .inl fallback
      · obtain ⟨omitted,listed,rfl⟩ := List.mem_map.mp seen
        by_cases legal : loopFree p.1 omitted = true
        · exact .inr ⟨omitted,listed,legal,enough⟩
        · exact .inl (by simpa [RookNestedCut.branchPrice,legal] using enough)
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

def quote (p : CoverInput) (cut : List Nat) : Option Nat :=
  if clique p.1 cut then (RookNestedCut.compile (Pivot.drop p.1 cut)).map (atCut p cut) else none

theorem quote_eq (p : CoverInput) (cut : List Nat) : quote p cut = RookNestedCut.quote p cut := by
  by_cases ok : clique p.1 cut = true
  · cases built : RookNestedCut.compile (Pivot.drop p.1 cut) with
    | none => simp [quote,RookNestedCut.quote,ok,built]
    | some ps => simp [quote,RookNestedCut.quote,ok,built,at_cut_eq built]
  · simp [quote,RookNestedCut.quote,ok]

def minimum (p : CoverInput) : Option Nat := (cuts p.1).findSome? (quote p)

theorem minimum_eq (p : CoverInput) : minimum p = RookNestedCut.minimum p := by
  have same : quote p = RookNestedCut.quote p := funext (quote_eq p)
  simp only [minimum,RookNestedCut.minimum,same]

def solve (q : WeightedQuery) : Option Bool := (minimum q.1).map (fun n => decide (n ≤ q.2))

theorem solve_eq (q : WeightedQuery) : solve q = RookNestedCut.solve q := by
  simp only [solve,RookNestedCut.solve,minimum_eq]

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := RookNestedCut.solve_exact ((solve_eq q).symm.trans answer)

theorem offers_bound (p : CoverInput) (cut : List Nat) : (offers p cut).length ≤
    2^(visible p.1 cut).length := RookDemandQuotient.compact_bound .. 

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandShared
