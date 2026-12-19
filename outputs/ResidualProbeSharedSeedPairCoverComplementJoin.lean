import ResidualProbeSharedSeedPairCoverIndependentJoinNative
import ResidualProbeSharedSeedPairCoverRookComponentPriceNative
import ResidualProbeSharedSeedPairCoverAdditiveNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

def complement (g : Edges) : Edges :=
  let active := vertices g
  active.flatMap fun a =>
    (active.filter fun b => decide (a ≠ b) && !adjacent g a b).map (a, ·)

theorem mem_complement {g : Edges} {a b : Nat} :
    (a,b) ∈ complement g ↔ a ∈ vertices g ∧ b ∈ vertices g ∧ a ≠ b ∧ ¬ Adjoins g a b := by
  simp only [complement,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,aLive,_,⟨bLive,ne,missing⟩,rfl,rfl⟩ => ⟨aLive,bLive,ne,fun link => missing (WeightedTwins.adjacent_iff.mpr link)⟩,
    fun ⟨aLive,bLive,ne,missing⟩ => ⟨a,aLive,b,⟨bLive,ne,fun yes => missing (WeightedTwins.adjacent_iff.mp yes)⟩,rfl,rfl⟩⟩

def blocks (g : Edges) : List (List Nat) := CoverAdditive.parts (complement g) (vertices g)

theorem blocks_cover (g : Edges) : (blocks g).flatten.toFinset = (vertices g).toFinset :=
  CoverAdditive.parts_cover _ _

theorem block_active {g : Edges} {part : List Nat} (offered : part ∈ blocks g) :
    part ⊆ vertices g := by
  intro x hx
  have inside : x ∈ (blocks g).flatten.toFinset := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨part,offered,hx⟩)
  exact List.mem_toFinset.mp ((blocks_cover g) ▸ inside)

theorem block_cross {g : Edges} {part : List Nat} (offered : part ∈ blocks g)
    {x y : Nat} (here : x ∈ part) (there : y ∈ IndependentJoin.outside g part) : Adjoins g x y := by
  obtain ⟨live,missing⟩ := IndependentJoin.mem_outside.mp there
  have all : y ∈ (blocks g).flatten.toFinset := (blocks_cover g).symm ▸ List.mem_toFinset.mpr live
  obtain ⟨other,listed,elsewhere⟩ := List.mem_flatten.mp (List.mem_toFinset.mp all)
  have pairwise : (blocks g).Pairwise (CoverAdditive.Separated (complement g)) :=
    CoverAdditive.parts_separated (List.nodup_dedup _)
  have relation : (blocks g).Pairwise (fun a b => a = b ∨ CoverAdditive.Separated (complement g) a b) :=
    pairwise.imp Or.inr
  have pair := List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
    (relation.imp fun rel => rel.imp Eq.symm CoverAdditive.Separated.symm) offered listed
  rcases pair with eq | separated
  · exact (missing (eq ▸ elsewhere)).elim
  · by_contra no
    have different : x ≠ y := fun eq => missing (eq ▸ here)
    exact separated.uncoupled x here y elsewhere (.inl
      (mem_complement.mpr ⟨block_active offered here,live,different,no⟩))

def totalCost (q : WeightedQuery) : Nat := CoverPlateau.listScore q.1.2 (vertices q.1.1)

def reserve (q : WeightedQuery) (total : Nat) (part : List Nat) : Nat :=
  total - CoverPlateau.listScore q.1.2 part

theorem reserve_exact_of_part {q : WeightedQuery} {part : List Nat}
    (active : part ⊆ vertices q.1.1) (unique : part.Nodup) :
    reserve q (totalCost q) part =
      CoverPlateau.score q.1.2 (IndependentJoin.outside q.1.1 part).toFinset := by
  let out := (IndependentJoin.outside q.1.1 part).toFinset
  have apart : Disjoint out part.toFinset := by
    refine Finset.disjoint_left.mpr fun x hx hi => ?_
    exact (IndependentJoin.mem_outside.mp (List.mem_toFinset.mp hx)).2 (List.mem_toFinset.mp hi)
  have whole : out ∪ part.toFinset = (vertices q.1.1).toFinset := by
    ext x
    simp only [out,Finset.mem_union,List.mem_toFinset,IndependentJoin.mem_outside]
    constructor
    · exact fun h => h.elim And.left (fun hx => active hx)
    · intro live
      by_cases same : x ∈ part
      · exact .inr same
      · exact .inl ⟨live,same⟩
  have add : CoverPlateau.score q.1.2 out + CoverPlateau.score q.1.2 part.toFinset =
      CoverPlateau.score q.1.2 (vertices q.1.1).toFinset := by
    rw [← whole]
    exact (Finset.sum_union apart).symm
  unfold reserve totalCost
  have activeUnique : (vertices q.1.1).Nodup := List.nodup_dedup _
  rw [CoverPlateau.listScore_eq _ activeUnique,CoverPlateau.listScore_eq _ unique]
  change _ = CoverPlateau.score q.1.2 out
  omega

theorem reserve_exact {q : WeightedQuery} {part : List Nat} (offered : part ∈ blocks q.1.1) :
    reserve q (totalCost q) part =
      CoverPlateau.score q.1.2 (IndependentJoin.outside q.1.1 part).toFinset :=
  reserve_exact_of_part (block_active offered) (CoverAdditive.parts_nodup offered)

def reduced (q : WeightedQuery) (total : Nat) (part : List Nat) : WeightedQuery :=
  ((CoverPlateau.inner q.1.1 part,q.1.2),q.2-reserve q total part)

private theorem outside_disjoint {g : Edges} (part : List Nat) :
    Disjoint (IndependentJoin.outside g part).toFinset part.toFinset := by
  refine Finset.disjoint_left.mpr fun x outside inside => ?_
  exact (IndependentJoin.mem_outside.mp (List.mem_toFinset.mp outside)).2 (List.mem_toFinset.mp inside)

theorem restore_cover_of_part {q : WeightedQuery} {part : List Nat}
    (active : part ⊆ vertices q.1.1) (unique : part.Nodup)
    (enough : reserve q (totalCost q) part ≤ q.2)
    (residual : weightedWithin (reduced q (totalCost q) part)) : weightedWithin q := by
  obtain ⟨s,covers,cost⟩ := residual
  let out := (IndependentJoin.outside q.1.1 part).toFinset
  let inside := s ∩ part.toFinset
  have disjoint : Disjoint out inside := (outside_disjoint part).mono_right Finset.inter_subset_right
  refine ⟨out ∪ inside,?_,?_⟩
  · intro e he
    by_cases a : e.1 ∈ part
    · by_cases b : e.2 ∈ part
      · exact (covers e (CoverPlateau.mem_inner.mpr ⟨he,a,b⟩)).imp
          (fun h => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr a⟩))
          (fun h => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr b⟩))
      · exact .inr (Finset.mem_union_left _ (List.mem_toFinset.mpr
          (IndependentJoin.mem_outside.mpr ⟨vertices_iff.mpr ⟨e,he,.inr rfl⟩,b⟩)))
    · exact .inl (Finset.mem_union_left _ (List.mem_toFinset.mpr
        (IndependentJoin.mem_outside.mpr ⟨vertices_iff.mpr ⟨e,he,.inl rfl⟩,a⟩)))
  · change CoverPlateau.score q.1.2 (out ∪ inside) ≤ q.2
    have summed : CoverPlateau.score q.1.2 (out ∪ inside) =
        CoverPlateau.score q.1.2 out + CoverPlateau.score q.1.2 inside := Finset.sum_union disjoint
    change CoverPlateau.score q.1.2 s ≤ q.2-reserve q (totalCost q) part at cost
    have contained : inside ⊆ s := Finset.inter_subset_left
    have trim := (Finset.sum_le_sum_of_subset (f := readWeight q.1.2) contained).trans cost
    have exactReserve : reserve q (totalCost q) part = CoverPlateau.score q.1.2 out := reserve_exact_of_part active unique
    change CoverPlateau.score q.1.2 inside ≤ _ at trim
    rw [summed,← exactReserve]
    omega

theorem restrict_cover_of_part {q : WeightedQuery} {s : Finset Nat} {part : List Nat}
    (active : part ⊆ vertices q.1.1) (unique : part.Nodup) (hit : edgeCover q.1.1 s)
    (limit : CoverPlateau.score q.1.2 s ≤ q.2)
    (paid : (IndependentJoin.outside q.1.1 part).toFinset ⊆ s) :
    reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part) := by
  let inside := s ∩ part.toFinset
  let out := (IndependentJoin.outside q.1.1 part).toFinset
  have cover : edgeCover (CoverPlateau.inner q.1.1 part) inside := by
    intro e he
    obtain ⟨actual,a,b⟩ := CoverPlateau.mem_inner.mp he
    exact (hit e actual).imp
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr a⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr b⟩)
  have disjoint : Disjoint out inside := (outside_disjoint part).mono_right Finset.inter_subset_right
  have sum : CoverPlateau.score q.1.2 (out ∪ inside) =
      CoverPlateau.score q.1.2 out + CoverPlateau.score q.1.2 inside := Finset.sum_union disjoint
  have sub : out ∪ inside ⊆ s := Finset.union_subset paid Finset.inter_subset_left
  have bounded : CoverPlateau.score q.1.2 (out ∪ inside) ≤ q.2 :=
    (Finset.sum_le_sum_of_subset (f := readWeight q.1.2) sub).trans limit
  have exactReserve : reserve q (totalCost q) part = CoverPlateau.score q.1.2 out := reserve_exact_of_part active unique
  rw [sum,← exactReserve] at bounded
  refine ⟨by omega,⟨inside,cover,?_⟩⟩
  change CoverPlateau.score q.1.2 inside ≤ q.2-reserve q (totalCost q) part
  omega

theorem restore_cover {q : WeightedQuery} {part : List Nat} (offered : part ∈ blocks q.1.1)
    (enough : reserve q (totalCost q) part ≤ q.2)
    (residual : weightedWithin (reduced q (totalCost q) part)) : weightedWithin q :=
  restore_cover_of_part (block_active offered) (CoverAdditive.parts_nodup offered) enough residual

theorem restrict_cover {q : WeightedQuery} {s : Finset Nat} {part : List Nat}
    (offered : part ∈ blocks q.1.1) (hit : edgeCover q.1.1 s)
    (limit : CoverPlateau.score q.1.2 s ≤ q.2)
    (paid : (IndependentJoin.outside q.1.1 part).toFinset ⊆ s) :
    reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part) :=
  restrict_cover_of_part (block_active offered) (CoverAdditive.parts_nodup offered) hit limit paid

theorem join_exact (q : WeightedQuery) (nonempty : blocks q.1.1 ≠ []) :
    weightedWithin q ↔ ∃ part ∈ blocks q.1.1,
      reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part) := by
  constructor
  · rintro ⟨s,hit,budget⟩
    by_cases all : ∀ v ∈ vertices q.1.1, v ∈ s
    · obtain ⟨part,offered⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨part,offered,restrict_cover offered hit budget
        (fun v hv => all v (IndependentJoin.mem_outside.mp (List.mem_toFinset.mp hv)).1)⟩
    · push Not at all
      obtain ⟨x,active,missing⟩ := all
      have found : x ∈ (blocks q.1.1).flatten.toFinset :=
        (blocks_cover q.1.1).symm ▸ List.mem_toFinset.mpr active
      obtain ⟨part,offered,xHere⟩ := List.mem_flatten.mp (List.mem_toFinset.mp found)
      refine ⟨part,offered,restrict_cover offered hit budget ?_⟩
      intro y hy
      exact (block_cross offered xHere (List.mem_toFinset.mp hy)).elim
        (fun edge => (hit (x,y) edge).resolve_left missing)
        (fun edge => (hit (y,x) edge).resolve_right missing)
  · rintro ⟨part,offered,enough,residual⟩
    exact restore_cover offered enough residual

def quoteAfter (q : WeightedQuery) (part : List Nat) (exterior : Nat) : Option WeightedQuery :=
  if exterior ≤ q.2 then
    let residual : WeightedQuery := ((CoverPlateau.inner q.1.1 part,q.1.2),q.2-exterior)
    match RookComponentPrice.minimum residual.1 with
    | some price => if price ≤ residual.2 then some IndependentJoin.accepted else none
    | none => some residual
  else none

def quote (q : WeightedQuery) (total : Nat) (part : List Nat) : Option WeightedQuery :=
  quoteAfter q part (reserve q total part)

theorem empty_within {q : WeightedQuery} (empty : q.1.1 = []) : weightedWithin q :=
  ⟨∅,by simp [edgeCover,empty],by simp⟩

theorem quote_after_exact (q : WeightedQuery) (part : List Nat) (exterior : Nat) :
    (∃ residual, quoteAfter q part exterior = some residual ∧ weightedWithin residual) ↔
      exterior ≤ q.2 ∧ weightedWithin ((CoverPlateau.inner q.1.1 part,q.1.2),q.2-exterior) := by
  unfold quoteAfter
  split
  next enough =>
    dsimp only
    cases cost : RookComponentPrice.minimum (CoverPlateau.inner q.1.1 part,q.1.2) with
    | none => simp [enough]
    | some n =>
      have exactCost := (RookComponentPrice.minimum_exact cost).within (q.2-exterior)
      have accepted : weightedWithin IndependentJoin.accepted := empty_within rfl
      by_cases affordable : n ≤ q.2-exterior <;> simp [affordable,accepted,enough,← exactCost]
  next expensive => simp [expensive]

theorem quote_exact (q : WeightedQuery) (part : List Nat) :
    (∃ residual, quote q (totalCost q) part = some residual ∧ weightedWithin residual) ↔
      reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part) :=
  quote_after_exact q part (reserve q (totalCost q) part)

def planWith (q : WeightedQuery) (total : Nat) (parts : List (List Nat)) : Option (List WeightedQuery) :=
  if parts.length ≤ 1 then none else some (parts.filterMap (quote q total))

def plan (q : WeightedQuery) : Option (List WeightedQuery) :=
  planWith q (totalCost q) (blocks q.1.1)

theorem plan_exact {q : WeightedQuery} {queries : List WeightedQuery} (h : plan q = some queries) :
    (∃ residual ∈ queries, weightedWithin residual) ↔ weightedWithin q := by
  unfold plan planWith at h
  split at h
  · contradiction
  · rename_i more
    have pending : blocks q.1.1 ≠ [] := fun empty => more (by simp [empty])
    obtain rfl := Option.some.inj h.symm
    rw [join_exact q pending]
    constructor
    · rintro ⟨residual,seen,yes⟩
      obtain ⟨part,offered,called⟩ := List.mem_filterMap.mp seen
      exact ⟨part,offered,(quote_exact q part).mp ⟨residual,called,yes⟩⟩
    · rintro ⟨part,offered,charged,yes⟩
      obtain ⟨residual,offeredLocal,feasible⟩ := (quote_exact q part).mpr ⟨charged,yes⟩
      exact ⟨residual,List.mem_filterMap.mpr ⟨part,offered,offeredLocal⟩,feasible⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin
