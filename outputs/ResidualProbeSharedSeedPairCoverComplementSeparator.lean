import ResidualProbeSharedSeedPairCoverComplementBridgeNative
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderNative
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCount
import ResidualProbeSharedSeedPairCoverSeparatorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator

open TwinQuotient (WeightedQuery weightedWithin)
open DoubleCover.Tie.FixedPoint (Adjoins)
open ComplementJoin (complement totalCost reserve reduced)
open CoverSeparator (remaining)
open CoverEliminate.Order.Interface (candidates candidates_spec candidates_nodup candidates_length)

abbrev Input := Edges × List Nat
abbrev Split := List Nat × List (List Nat)

def input (g : Edges) : Input := (complement g,vertices g)

def lobes (base : Input) (cut : List Nat) : List (List Nat) :=
  CoverAdditive.parts base.1 (remaining base.2 cut)

def cuts : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n+1, names => cuts n names ++ candidates (n+1) names

theorem mem_cuts {n : Nat} {names cut : List Nat} :
    cut ∈ cuts n names ↔ 0 < cut.length ∧ cut.length ≤ n ∧ cut ⊆ names ∧ cut.Pairwise (· < ·) := by
  induction n with
  | zero =>
    constructor
    · intro impossible
      exact (List.not_mem_nil impossible).elim
    · rintro ⟨positive,small,_,_⟩
      omega
  | succ n ih =>
    rw [cuts,List.mem_append,ih,candidates_spec]
    constructor
    · rintro (⟨positive,small,sub,sorted⟩ | ⟨size,sub,sorted⟩)
      · exact ⟨positive,by omega,sub,sorted⟩
      · exact ⟨by omega,by omega,sub,sorted⟩
    · rintro ⟨positive,small,sub,sorted⟩
      by_cases atMost : cut.length ≤ n
      · exact .inl ⟨positive,atMost,sub,sorted⟩
      · exact .inr ⟨by omega,sub,sorted⟩

theorem cuts_nodup {names : List Nat} (unique : names.Nodup) (cap : Nat) :
    (cuts cap names).Nodup := by
  induction cap with
  | zero => simp [cuts]
  | succ cap prior =>
    rw [cuts,List.nodup_append]
    refine ⟨prior,candidates_nodup unique _,?_⟩
    rintro a first _ later rfl
    have old := (mem_cuts.mp first).2.1
    have new := (candidates_spec.mp later).1
    omega

theorem cuts_count {names : List Nat} (unique : names.Nodup) (cap : Nat) :
    (cuts cap names).length = ∑ i ∈ Finset.range cap, names.length.choose (i+1) := by
  induction cap with
  | zero => simp [cuts]
  | succ cap prior =>
    rw [cuts,List.length_append,prior,candidates_length unique,Finset.sum_range_succ]

def offer (base : Input) (cut : List Nat) : Option Split :=
  let parts := lobes base cut
  if 1 < parts.length then some (cut,parts) else none

def discover (cap : Nat) (g : Edges) : Option Split :=
  let base := input g
  (cuts cap base.2).findSome? (offer base)

theorem discover_sound {cap : Nat} {g : Edges} {data : Split} (hit : discover cap g = some data) :
    data.1 ∈ cuts cap (vertices g) ∧ data.2 = lobes (input g) data.1 ∧ 1 < data.2.length := by
  unfold discover at hit
  dsimp only at hit
  obtain ⟨candidate,allowed,seen⟩ := List.exists_of_findSome?_eq_some hit
  unfold offer at seen
  dsimp only at seen
  split at seen
  next enough =>
    obtain rfl := Option.some.inj seen.symm
    exact ⟨allowed,rfl,enough⟩
  next => contradiction

theorem discover_complete {cap : Nat} {g : Edges} {cut : List Nat}
    (candidate : cut ∈ cuts cap (vertices g)) (split : 1 < (lobes (input g) cut).length) :
    (discover cap g).isSome = true := by
  cases found : discover cap g with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp found cut candidate
    simp [offer,split] at absent
  | some data => rfl

private theorem remaining_mem {names cut : List Nat} {x : Nat} :
    x ∈ remaining names cut ↔ x ∈ names ∧ x ∉ cut := by
  simp [remaining,List.mem_filter]

theorem lobes_cover (g : Edges) (cut : List Nat) :
    (lobes (input g) cut).flatten.toFinset = (remaining (vertices g) cut).toFinset :=
  CoverAdditive.parts_cover _ _

private theorem lobe_off_cut {g : Edges} {cut part : List Nat}
    (member : part ∈ lobes (input g) cut) {x : Nat} (here : x ∈ part) :
    x ∈ vertices g ∧ x ∉ cut := by
  have used : x ∈ (lobes (input g) cut).flatten.toFinset :=
    List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨part,member,here⟩)
  exact remaining_mem.mp (List.mem_toFinset.mp ((lobes_cover g cut) ▸ used))

theorem lifted_active {g : Edges} {cut part : List Nat}
    (active : cut ⊆ vertices g) (member : part ∈ lobes (input g) cut) :
    cut ++ part ⊆ vertices g := by
  intro x live
  exact (List.mem_append.mp live).elim (fun hx => active hx) (fun hx => (lobe_off_cut member hx).1)

theorem lifted_nodup {g : Edges} {cut part : List Nat} (unique : cut.Nodup)
    (member : part ∈ lobes (input g) cut) : (cut ++ part).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨unique,CoverAdditive.parts_nodup member,?_⟩
  rintro x h _ seen rfl
  exact (lobe_off_cut member seen).2 h

theorem outside_cross {g : Edges} {cut part : List Nat} (member : part ∈ lobes (input g) cut)
    {x y : Nat} (inside : x ∈ part) (outside : y ∈ IndependentJoin.outside g (cut ++ part)) :
    Adjoins g x y := by
  obtain ⟨yLive,yAbsent⟩ := IndependentJoin.mem_outside.mp outside
  have yOff : y ∈ remaining (vertices g) cut :=
    remaining_mem.mpr ⟨yLive,fun h => yAbsent (List.mem_append_left _ h)⟩
  have found : y ∈ (lobes (input g) cut).flatten.toFinset :=
    (lobes_cover g cut).symm ▸ List.mem_toFinset.mpr yOff
  obtain ⟨other,listOther,insideOther⟩ := List.mem_flatten.mp (List.mem_toFinset.mp found)
  have unique : (remaining (vertices g) cut).Nodup := (List.nodup_dedup _).filter _
  have pairwise : (lobes (input g) cut).Pairwise (CoverAdditive.Separated (complement g)) :=
    CoverAdditive.parts_separated unique
  have relation : (lobes (input g) cut).Pairwise (fun a b => a = b ∨ CoverAdditive.Separated (complement g) a b) :=
    pairwise.imp Or.inr
  have separated := List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
    (relation.imp fun h => h.imp Eq.symm CoverAdditive.Separated.symm) member listOther
  rcases separated with eq | apart
  · exact (yAbsent (List.mem_append_right _ (eq ▸ insideOther))).elim
  · by_contra no
    have ne : x ≠ y := fun eq => yAbsent (List.mem_append_right _ (eq ▸ inside))
    exact apart.uncoupled x inside y insideOther (.inl
      (ComplementJoin.mem_complement.mpr ⟨(lobe_off_cut member inside).1,yLive,ne,no⟩))

theorem split_exact (q : WeightedQuery) {cut : List Nat} (active : cut ⊆ vertices q.1.1)
    (unique : cut.Nodup) (split : lobes (input q.1.1) cut ≠ []) :
    weightedWithin q ↔ ∃ part ∈ lobes (input q.1.1) cut,
      reserve q (totalCost q) (cut ++ part) ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) (cut ++ part)) := by
  constructor
  · rintro ⟨s,hit,bound⟩
    by_cases all : ∀ v ∈ remaining (vertices q.1.1) cut, v ∈ s
    · obtain ⟨part,member⟩ := List.exists_mem_of_ne_nil _ split
      refine ⟨part,member,ComplementJoin.restrict_cover_of_part (lifted_active active member)
        (lifted_nodup unique member) hit bound ?_⟩
      intro y hy
      obtain ⟨live,away⟩ := IndependentJoin.mem_outside.mp (List.mem_toFinset.mp hy)
      exact all y (remaining_mem.mpr ⟨live,fun here => away (List.mem_append_left _ here)⟩)
    · push Not at all
      obtain ⟨x,live,omitted⟩ := all
      have found : x ∈ (lobes (input q.1.1) cut).flatten.toFinset :=
        (lobes_cover q.1.1 cut).symm ▸ List.mem_toFinset.mpr live
      obtain ⟨part,member,inside⟩ := List.mem_flatten.mp (List.mem_toFinset.mp found)
      refine ⟨part,member,ComplementJoin.restrict_cover_of_part (lifted_active active member)
        (lifted_nodup unique member) hit bound ?_⟩
      intro y hy
      exact (outside_cross member inside (List.mem_toFinset.mp hy)).elim
        (fun e => (hit (x,y) e).resolve_left omitted)
        (fun e => (hit (y,x) e).resolve_right omitted)
  · rintro ⟨part,member,cost,covered⟩
    exact ComplementJoin.restore_cover_of_part (lifted_active active member) (lifted_nodup unique member) cost covered

def quoteLobe (q : WeightedQuery) (total cutMass : Nat) (cut part : List Nat) : Option WeightedQuery :=
  let outsideMass := total - (cutMass + CoverPlateau.listScore q.1.2 part)
  ComplementJoin.quoteAfter q (cut ++ part) outsideMass

theorem quote_lobe_eq (q : WeightedQuery) (total : Nat) (cut part : List Nat) :
    quoteLobe q total (CoverPlateau.listScore q.1.2 cut) cut part =
      ComplementJoin.quote q total (cut ++ part) := by
  simp [quoteLobe,ComplementJoin.quote,reserve,CoverPlateau.listScore,List.map_append,List.sum_append]

def quotes (q : WeightedQuery) (total : Nat) (data : Split) : List WeightedQuery :=
  let cutMass := CoverPlateau.listScore q.1.2 data.1
  data.2.filterMap (quoteLobe q total cutMass data.1)

def plan (cap : Nat) (q : WeightedQuery) : Option (List WeightedQuery) :=
  (discover cap q.1.1).map (quotes q (totalCost q))

theorem plan_exact {cap : Nat} {q : WeightedQuery} {pending : List WeightedQuery}
    (found : plan cap q = some pending) : (∃ r ∈ pending, weightedWithin r) ↔ weightedWithin q := by
  cases selected : discover cap q.1.1 with
  | none => simp [plan,selected] at found
  | some data =>
    obtain ⟨cut,parts⟩ := data
    obtain ⟨inside,shape,many⟩ := discover_sound selected
    change parts = lobes (input q.1.1) cut at shape
    subst parts
    obtain ⟨_,_,active,sorted⟩ := mem_cuts.mp inside
    have nonempty : lobes (input q.1.1) cut ≠ [] := fun empty => by simp [empty] at many
    have eq : quotes q (totalCost q) (cut,lobes (input q.1.1) cut) = pending := by
      simpa [plan,selected] using found
    rw [← eq,split_exact q active sorted.nodup nonempty]
    constructor
    · rintro ⟨r,seen,yes⟩
      obtain ⟨part,member,quoted⟩ := List.mem_filterMap.mp seen
      rw [quote_lobe_eq] at quoted
      exact ⟨part,member,(ComplementJoin.quote_exact q (cut ++ part)).mp ⟨r,quoted,yes⟩⟩
    · rintro ⟨part,member,pay,feasible⟩
      obtain ⟨r,quoted,yes⟩ := (ComplementJoin.quote_exact q (cut ++ part)).mpr ⟨pay,feasible⟩
      exact ⟨r,List.mem_filterMap.mpr ⟨part,member,(quote_lobe_eq ..).trans quoted⟩,yes⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator
