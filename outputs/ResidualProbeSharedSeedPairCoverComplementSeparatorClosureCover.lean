import ResidualProbeSharedSeedPairCoverComplementSeparatorClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated

open Function
open DoubleCover.Tie.FixedPoint (Adjoins)
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open ComplementSeparator (input lobes)
open ComplementJoin (complement totalCost reserve reduced)
open CoverSeparator (remaining)

def Supports (q : WeightedQuery) (names : List Nat) : Prop :=
  ∃ s : Finset Nat, edgeCover q.1.1 s ∧ CoverPlateau.score q.1.2 s ≤ q.2 ∧
    ∀ x ∈ vertices q.1.1, x ∉ s → x ∈ names

private theorem complement_lobe_cross {g : Edges} {names cut lobe : List Nat}
    (unique : names.Nodup) (active : names ⊆ vertices g)
    (part : lobe ∈ lobes (complement g,names) cut)
    {x y : Nat} (here : x ∈ lobe) (yActive : y ∈ names) (offCut : y ∉ cut) (offLobe : y ∉ lobe) :
    Adjoins g x y := by
  let rest := remaining names cut
  let ps := lobes (complement g,names) cut
  have cover : ps.flatten.toFinset = rest.toFinset := CoverAdditive.parts_cover _ _
  have stored : y ∈ rest := by simp [rest,remaining,yActive,offCut]
  obtain ⟨other,member,hy⟩ := List.mem_flatten.mp
    (List.mem_toFinset.mp (cover.symm ▸ List.mem_toFinset.mpr stored))
  have xRest : x ∈ rest := List.mem_toFinset.mp (cover ▸
    List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨lobe,part,here⟩))
  have xLive : x ∈ vertices g := active (List.mem_filter.mp xRest).1
  have pairwise : ps.Pairwise (CoverAdditive.Separated (complement g)) :=
    CoverAdditive.parts_separated (unique.filter _)
  have relation : ps.Pairwise (fun a b => a = b ∨ CoverAdditive.Separated (complement g) a b) :=
    pairwise.imp Or.inr
  have together := List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
    (relation.imp fun both => both.imp Eq.symm CoverAdditive.Separated.symm) part member
  rcases together with eq | apart
  · exact (offLobe (eq ▸ hy)).elim
  · by_contra no
    have diff : x ≠ y := fun same => offLobe (same ▸ here)
    exact apart.uncoupled x here y hy (.inl
      (ComplementJoin.mem_complement.mpr ⟨xLive,active yActive,diff,no⟩))

theorem refinement_cover {cap : Nat} {q : WeightedQuery} {names : List Nat} {children : Parts}
    (valid : names.Nodup ∧ names ⊆ vertices q.1.1)
    (found : refinePart cap (complement q.1.1) names = some children) :
    Supports q names ↔ ∃ part ∈ children, Supports q part := by
  obtain ⟨_,cut,_,_,_,many,rfl⟩ := refinement found
  constructor
  · rintro ⟨s,hit,budget,contained⟩
    by_cases all : ∀ x ∈ names, x ∉ cut → x ∈ s
    · have nonempty : lobes (complement q.1.1,names) cut ≠ [] := fun empty => by simp [empty] at many
      obtain ⟨lobe,used⟩ := List.exists_mem_of_ne_nil _ nonempty
      refine ⟨cut ++ lobe,List.mem_map_of_mem used,⟨s,hit,budget,?_⟩⟩
      intro x live missed
      have here := contained x live missed
      exact List.mem_append_left _ (by
        by_contra absent
        exact missed (all x here absent))
    · push Not at all
      obtain ⟨x,inside,xOff,xOmitted⟩ := all
      let rest := remaining names cut
      have xRest : x ∈ rest := by simp [rest,remaining,inside,xOff]
      have coverage := CoverAdditive.parts_cover (complement q.1.1) rest
      obtain ⟨lobe,used,xThere⟩ := List.mem_flatten.mp
        (List.mem_toFinset.mp (coverage.symm ▸ List.mem_toFinset.mpr xRest))
      refine ⟨cut ++ lobe,List.mem_map_of_mem used,⟨s,hit,budget,?_⟩⟩
      intro y live omitted
      have yHere := contained y live omitted
      by_cases yCut : y ∈ cut
      · exact List.mem_append_left _ yCut
      · apply List.mem_append_right _
        by_contra missing
        have edge := complement_lobe_cross valid.1 valid.2 used xThere yHere yCut missing
        exact edge.elim (fun e => (hit (x,y) e).elim xOmitted omitted)
          (fun e => (hit (y,x) e).elim omitted xOmitted)
  · rintro ⟨part,used,s,hit,budget,contained⟩
    refine ⟨s,hit,budget,?_⟩
    intro x live omitted
    exact ((refinement_keys found part used).2) (contained x live omitted)

private def Possible (q : WeightedQuery) (s : State) : Prop :=
  ∃ part ∈ s.1 ++ s.2, Supports q part

theorem step_cover {cap : Nat} (q : WeightedQuery) (s : State) (keys : withinKeys (input q.1.1) s) :
    Possible q (step cap (complement q.1.1) s) ↔ Possible q s := by
  rcases s with ⟨pending,done⟩
  cases pending with
  | nil => rfl
  | cons first tail =>
    have valid := keys first (List.mem_append_left _ (List.mem_cons_self ..))
    cases result : refinePart cap (complement q.1.1) first with
    | none =>
      simp only [step,result,Possible,List.mem_append,List.mem_cons]
      aesop
    | some children =>
      have rule := refinement_cover valid result
      simp only [step,result,Possible,List.mem_append,List.mem_cons]
      constructor
      · rintro ⟨part,(new | later) | used,covered⟩
        · exact ⟨first,.inl (.inl rfl),rule.mpr ⟨part,new,covered⟩⟩
        · exact ⟨part,.inl (.inr later),covered⟩
        · exact ⟨part,.inr used,covered⟩
      · rintro ⟨part,(rfl | later) | used,covered⟩
        · obtain ⟨next,here,yes⟩ := rule.mp covered
          exact ⟨next,.inl (.inl here),yes⟩
        · exact ⟨part,.inl (.inr later),covered⟩
        · exact ⟨part,.inr used,covered⟩

theorem complete_supports (cap : Nat) (q : WeightedQuery) :
    (∃ part ∈ (run cap (input q.1.1)).2, Supports q part) ↔ weightedWithin q := by
  have initialExact : Possible q (initial (input q.1.1)) ↔ weightedWithin q := by
    constructor
    · rintro ⟨_,_,s,cover,budget,_⟩
      exact ⟨s,cover,budget⟩
    · rintro ⟨s,cover,budget⟩
      refine ⟨(vertices q.1.1).dedup,by simp [initial,input],s,cover,budget,?_⟩
      exact fun _ live _ => List.mem_dedup.mpr live
  have invariant (i : Nat) :
      Possible q ((step cap (complement q.1.1))^[i] (initial (input q.1.1))) ↔ weightedWithin q := by
    induction i with
    | zero => exact initialExact
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step_cover q _ (iterate_bounds cap (input q.1.1) i).1).trans ih
  have complete := invariant (fuel cap (input q.1.1))
  change Possible q (run cap (input q.1.1)) ↔ _ at complete
  simpa only [Possible,run_finishes,List.nil_append] using complete

theorem local_cover_iff {q : WeightedQuery} {part : List Nat}
    (valid : part.Nodup ∧ part ⊆ vertices q.1.1) :
    (reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part)) ↔
      Supports q part := by
  let exterior := (IndependentJoin.outside q.1.1 part).toFinset
  have cost : reserve q (totalCost q) part = CoverPlateau.score q.1.2 exterior :=
    ComplementJoin.reserve_exact_of_part valid.2 valid.1
  constructor
  · rintro ⟨adjusted,s,hit,budget⟩
    let remainder := s \ exterior
    have disjoint : Disjoint exterior remainder := Finset.disjoint_left.mpr (fun _ hx hy =>
      (Finset.mem_sdiff.mp hy).2 hx)
    refine ⟨exterior ∪ remainder,?_,?_,?_⟩
    · intro e he
      have payOff {x : Nat} (live : x ∈ vertices q.1.1) (off : x ∉ part) :
          x ∈ exterior ∪ remainder := Finset.mem_union_left _
            (List.mem_toFinset.mpr (IndependentJoin.mem_outside.mpr ⟨live,off⟩))
      have keep {x : Nat} (hx : x ∈ s) : x ∈ exterior ∪ remainder := by
        by_cases already : x ∈ exterior
        · exact Finset.mem_union_left _ already
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,already⟩)
      by_cases first : e.1 ∈ part
      · by_cases second : e.2 ∈ part
        · exact (hit e (CoverPlateau.mem_inner.mpr ⟨he,first,second⟩)).imp keep keep
        · exact .inr (payOff (vertices_iff.mpr ⟨e,he,.inr rfl⟩) second)
      · exact .inl (payOff (vertices_iff.mpr ⟨e,he,.inl rfl⟩) first)
    · change CoverPlateau.score q.1.2 s ≤ q.2-reserve q (totalCost q) part at budget
      have lower : CoverPlateau.score q.1.2 remainder ≤ CoverPlateau.score q.1.2 s :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have add : CoverPlateau.score q.1.2 (exterior ∪ remainder) =
          CoverPlateau.score q.1.2 exterior + CoverPlateau.score q.1.2 remainder :=
        Finset.sum_union disjoint
      rw [add,← cost]
      omega
    · intro x live missed
      by_contra absent
      exact missed (Finset.mem_union_left _ (List.mem_toFinset.mpr
        (IndependentJoin.mem_outside.mpr ⟨live,absent⟩)))
  · rintro ⟨s,hit,cap,contained⟩
    apply ComplementJoin.restrict_cover_of_part valid.2 valid.1 hit cap
    intro x hx
    obtain ⟨live,off⟩ := IndependentJoin.mem_outside.mp (List.mem_toFinset.mp hx)
    by_contra no
    exact off (contained x live no)

def plan (cap : Nat) (q : WeightedQuery) : Option (List WeightedQuery) :=
  ComplementJoin.planWith q (totalCost q) (run cap (input q.1.1)).2

theorem plan_exact {cap : Nat} {q : WeightedQuery} {pending : List WeightedQuery}
    (found : plan cap q = some pending) : (∃ r ∈ pending, weightedWithin r) ↔ weightedWithin q := by
  let finished := (run cap (input q.1.1)).2
  have valid (part : List Nat) (used : part ∈ finished) : part.Nodup ∧ part ⊆ vertices q.1.1 :=
    (iterate_bounds cap (input q.1.1) (fuel cap (input q.1.1))).1 part (List.mem_append_right _ used)
  change ComplementJoin.planWith q (totalCost q) finished = some pending at found
  unfold ComplementJoin.planWith at found
  split at found
  · contradiction
  · obtain rfl := Option.some.inj found.symm
    rw [← complete_supports cap q]
    constructor
    · rintro ⟨residual,seen,yes⟩
      obtain ⟨part,offered,quoted⟩ := List.mem_filterMap.mp seen
      exact ⟨part,offered,(local_cover_iff (valid part offered)).mp
        ((ComplementJoin.quote_exact q part).mp ⟨residual,quoted,yes⟩)⟩
    · rintro ⟨part,offered,covered⟩
      obtain ⟨residual,quoted,yes⟩ := (ComplementJoin.quote_exact q part).mpr
        ((local_cover_iff (valid part offered)).mpr covered)
      exact ⟨residual,List.mem_filterMap.mpr ⟨part,offered,quoted⟩,yes⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated
