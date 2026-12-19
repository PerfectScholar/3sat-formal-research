import ResidualProbeSharedSeedPairCoverComplementJoinNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open ComplementJoin (complement mem_complement totalCost reserve reduced)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut (remove mem_remove)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Arc Walk)

def mirror (e : Nat × Nat) : Nat × Nat := (e.2,e.1)

def withoutPair (h : Edges) (e : Nat × Nat) : Edges := remove h [e,mirror e]

def disconnectedAfter (h : Edges) (e : Nat × Nat) : Bool :=
  let table := aliases (withoutPair h e)
  decide (lookup table e.1 ≠ lookup table e.2)

theorem disconnected_iff {h : Edges} {e : Nat × Nat} :
    disconnectedAfter h e = true ↔ ¬ Walk (withoutPair h e) e.1 e.2 := by
  simp only [disconnectedAfter,decide_eq_true_eq]
  exact not_congr (representative_exact ..)

def bridges (h : Edges) : Edges :=
  h.filter fun e => if e.1 < e.2 then disconnectedAfter h e else false

theorem mem_bridges {h : Edges} {e : Nat × Nat} :
    e ∈ bridges h ↔ e ∈ h ∧ e.1 < e.2 ∧ ¬ Walk (withoutPair h e) e.1 e.2 := by
  by_cases ordered : e.1 < e.2 <;> simp [bridges,ordered,disconnected_iff]

def marks (bs : Edges) : Edges := bs.flatMap fun e => [e,mirror e]

theorem mem_marks {bs : Edges} {e : Nat × Nat} :
    e ∈ marks bs ↔ e ∈ bs ∨ mirror e ∈ bs := by
  have twice (x : Nat × Nat) : mirror (mirror x) = x := by cases x; rfl
  constructor
  · rintro found
    obtain ⟨p,present,one⟩ := List.mem_flatMap.mp found
    rcases List.mem_cons.mp one with rfl | moved
    · exact .inl present
    · have eq := List.mem_singleton.mp moved
      rw [eq,twice]
      exact .inr present
  · rintro (first | second)
    · exact List.mem_flatMap.mpr ⟨e,first,by simp⟩
    · exact List.mem_flatMap.mpr ⟨mirror e,second,by simp [twice]⟩

def retained (h cuts : Edges) : Edges := remove h (marks cuts)

def blocksAfter (g h cuts : Edges) : List (List Nat) :=
  CoverAdditive.parts (retained h cuts) (vertices g)

def blocks (g : Edges) : List (List Nat) :=
  let h := complement g
  blocksAfter g h (bridges h)

theorem blocks_cover (g : Edges) : (blocks g).flatten.toFinset = (vertices g).toFinset :=
  CoverAdditive.parts_cover _ _

theorem block_active {g : Edges} {part : List Nat} (member : part ∈ blocks g) :
    part ⊆ vertices g := by
  intro x here
  have row : x ∈ (blocks g).flatten.toFinset := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨part,member,here⟩)
  exact List.mem_toFinset.mp ((blocks_cover g) ▸ row)

theorem block_nodup {g : Edges} {part : List Nat} (member : part ∈ blocks g) :
    part.Nodup := CoverAdditive.parts_nodup member

theorem cross_missing_is_bridge {g : Edges} {part : List Nat} (member : part ∈ blocks g)
    {x y : Nat} (here : x ∈ part) (there : y ∈ IndependentJoin.outside g part) (no : ¬ Adjoins g x y) :
    (x,y) ∈ bridges (complement g) ∨ (y,x) ∈ bridges (complement g) := by
  obtain ⟨live,apart⟩ := IndependentJoin.mem_outside.mp there
  let h := complement g
  let cuts := bridges h
  have present : (x,y) ∈ h := mem_complement.mpr ⟨block_active member here,live,fun eq => apart (eq ▸ here),no⟩
  have stored : y ∈ (blocks g).flatten.toFinset := (blocks_cover g).symm ▸ List.mem_toFinset.mpr live
  obtain ⟨other,listed,elsewhere⟩ := List.mem_flatten.mp (List.mem_toFinset.mp stored)
  have between : (blocks g).Pairwise (CoverAdditive.Separated (retained h cuts)) :=
    CoverAdditive.parts_separated (List.nodup_dedup _)
  have relation : (blocks g).Pairwise (fun a b => a = b ∨ CoverAdditive.Separated (retained h cuts) a b) :=
    between.imp Or.inr
  have alternatives := List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
    (relation.imp fun p => p.imp Eq.symm CoverAdditive.Separated.symm) member listed
  rcases alternatives with same | separated
  · exact (apart (same ▸ elsewhere)).elim
  · have marked : (x,y) ∈ marks cuts := by
      by_contra missed
      exact separated.uncoupled x here y elsewhere (.inl (mem_remove.mpr ⟨present,missed⟩))
    exact mem_marks.mp marked

private theorem missing_link {g : Edges} {s : Finset Nat} {x y : Nat} (cover : edgeCover g s)
    (a : x ∉ s) (b : y ∉ s) : ¬ Adjoins g x y :=
  fun link => link.elim (fun e => (cover (x,y) e).elim a b) (fun e => (cover (y,x) e).elim b a)

theorem no_third_omission {g : Edges} {s : Finset Nat} {e : Nat × Nat}
    (cut : e ∈ bridges (complement g)) (cover : edgeCover g s) (a : e.1 ∉ s) (b : e.2 ∉ s)
    {x : Nat} (live : x ∈ vertices g) (otherA : x ≠ e.1) (otherB : x ≠ e.2) : x ∈ s := by
  by_contra absent
  obtain ⟨edge,sorted,bridge⟩ := mem_bridges.mp cut
  obtain ⟨aLive,bLive,_,_⟩ := mem_complement.mp edge
  have go : (e.1,x) ∈ complement g :=
    mem_complement.mpr ⟨aLive,live,otherA.symm,missing_link cover a absent⟩
  have back : (x,e.2) ∈ complement g :=
    mem_complement.mpr ⟨live,bLive,otherB,missing_link cover absent b⟩
  have pass {p : Nat × Nat} (he : p ∈ complement g) (different : p ≠ e) (reversed : p ≠ mirror e) :
      p ∈ withoutPair (complement g) e := by
    apply mem_remove.mpr
    exact ⟨he,by simp [different,reversed]⟩
  have first := pass go (fun eq => otherB (congrArg Prod.snd eq))
    (fun eq => sorted.ne (congrArg Prod.fst eq))
  have last := pass back (fun eq => otherA (congrArg Prod.fst eq))
    (fun eq => sorted.ne (congrArg Prod.snd eq).symm)
  exact bridge ((Relation.ReflTransGen.single (show Arc _ _ _ from .inl first)).tail (.inl last))

def eligible (g : Edges) (e : Nat × Nat) : Bool :=
  !adjacent g e.1 e.1 && !adjacent g e.2 e.2

theorem eligible_iff {g : Edges} {e : Nat × Nat} :
    eligible g e = true ↔ (e.1,e.1) ∉ g ∧ (e.2,e.2) ∉ g := by
  simp [eligible,adjacent]

def saving (q : WeightedQuery) (e : Nat × Nat) : Nat :=
  if eligible q.1.1 e then readWeight q.1.2 e.1 + readWeight q.1.2 e.2 else 0

def bestSaving (q : WeightedQuery) (cuts : Edges) : Nat :=
  (cuts.map (saving q)).foldl max 0

private theorem maximum_fold (ns : List Nat) (init : Nat) :
    (∀ x ∈ init::ns, x ≤ ns.foldl max init) ∧ ns.foldl max init ∈ init::ns := by
  induction ns generalizing init with
  | nil => simp
  | cons a rest ih =>
    change (∀ x ∈ init::a::rest, x ≤ rest.foldl max (max init a)) ∧
      rest.foldl max (max init a) ∈ init::a::rest
    obtain ⟨bound,mem⟩ := ih (max init a)
    constructor
    · intro x seen
      rcases List.mem_cons.mp seen with rfl | old
      · exact (le_max_left ..).trans (bound _ (List.mem_cons_self ..))
      · rcases List.mem_cons.mp old with rfl | prev
        · exact (le_max_right ..).trans (bound _ (List.mem_cons_self ..))
        · exact bound x (List.mem_cons_of_mem _ prev)
    · rcases List.mem_cons.mp mem with eq | prev
      · rcases le_total init a with low | high
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (eq.trans (max_eq_right low)))))
        · exact List.mem_cons.mpr (.inl (eq.trans (max_eq_left high)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ prev)

theorem saving_le_best {q : WeightedQuery} {cuts : Edges} {e : Nat × Nat} (member : e ∈ cuts) :
    saving q e ≤ bestSaving q cuts :=
  (maximum_fold (cuts.map (saving q)) 0).1 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem member))

theorem best_witness (q : WeightedQuery) (cuts : Edges) :
    bestSaving q cuts = 0 ∨ ∃ e ∈ cuts, saving q e = bestSaving q cuts := by
  exact (List.mem_cons.mp (maximum_fold (cuts.map (saving q)) 0).2).imp id List.mem_map.mp

private def withoutEnds (g : Edges) (e : Nat × Nat) : Finset Nat :=
  (vertices g).toFinset \ ({e.1,e.2} : Finset Nat)

private theorem pair_score {q : WeightedQuery} {e : Nat × Nat}
    (edge : e ∈ complement q.1.1) (ok : eligible q.1.1 e = true) :
    totalCost q - saving q e = CoverPlateau.score q.1.2 (withoutEnds q.1.1 e) := by
  obtain ⟨left,right,apart,_⟩ := mem_complement.mp edge
  have inside : ({e.1,e.2} : Finset Nat) ⊆ (vertices q.1.1).toFinset :=
    Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr left,
      Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr right)⟩
  have split := Finset.sum_sdiff (f := readWeight q.1.2) inside
  have liveUnique : (vertices q.1.1).Nodup := List.nodup_dedup _
  rw [Finset.sum_pair apart] at split
  unfold totalCost saving
  rw [CoverPlateau.listScore_eq _ liveUnique,ite_eq_left ok]
  change CoverPlateau.score q.1.2 (withoutEnds q.1.1 e) +
    (readWeight q.1.2 e.1 + readWeight q.1.2 e.2) =
    CoverPlateau.score q.1.2 (vertices q.1.1).toFinset at split
  rw [← split,Nat.add_sub_cancel]

private theorem cover_without_ends {g : Edges} {e : Nat × Nat}
    (edge : e ∈ complement g) (ok : eligible g e = true) : edgeCover g (withoutEnds g e) := by
  obtain ⟨_,_,_,noCross⟩ := mem_complement.mp edge
  obtain ⟨noA,noB⟩ := eligible_iff.mp ok
  intro p actual
  have within (x : Nat) (live : x ∈ vertices g) (apart : x ≠ e.1 ∧ x ≠ e.2) : x ∈ withoutEnds g e :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr live,by simp [apart.1,apart.2]⟩
  by_cases a : p.1 = e.1 ∨ p.1 = e.2
  · by_cases b : p.2 = e.1 ∨ p.2 = e.2
    · rcases p with ⟨x,y⟩
      rcases a with rfl | rfl <;> rcases b with rfl | rfl
      · exact (noA actual).elim
      · exact (noCross (.inl actual)).elim
      · exact (noCross (.inr actual)).elim
      · exact (noB actual).elim
    · exact .inr (within _ (vertices_iff.mpr ⟨p,actual,.inr rfl⟩)
        ⟨fun same => b (.inl same),fun same => b (.inr same)⟩)
  · exact .inl (within _ (vertices_iff.mpr ⟨p,actual,.inl rfl⟩)
      ⟨fun same => a (.inl same),fun same => a (.inr same)⟩)

private theorem full_cover_if_affords {q : WeightedQuery} (enough : totalCost q ≤ q.2) :
    weightedWithin q := by
  have unique : (vertices q.1.1).Nodup := List.nodup_dedup _
  refine ⟨(vertices q.1.1).toFinset,?_,?_⟩
  · exact fun e he => .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  · change CoverPlateau.score q.1.2 (vertices q.1.1).toFinset ≤ q.2
    exact (CoverPlateau.listScore_eq _ unique) ▸ enough

theorem best_affords {q : WeightedQuery}
    (enough : totalCost q - bestSaving q (bridges (complement q.1.1)) ≤ q.2) : weightedWithin q := by
  rcases best_witness q (bridges (complement q.1.1)) with zero | ⟨e,member,best⟩
  · exact full_cover_if_affords (by simpa [zero] using enough)
  · rw [← best] at enough
    cases ok : eligible q.1.1 e with
    | false => exact full_cover_if_affords (by simpa [saving,ok] using enough)
    | true =>
      have edge : e ∈ complement q.1.1 := (mem_bridges.mp member).1
      have paid : CoverPlateau.score q.1.2 (withoutEnds q.1.1 e) ≤ q.2 := (pair_score edge ok) ▸ enough
      exact ⟨withoutEnds q.1.1 e,cover_without_ends edge ok,paid⟩

theorem omitting_bridge_affords {q : WeightedQuery} {s : Finset Nat} {e : Nat × Nat}
    (cut : e ∈ bridges (complement q.1.1)) (hit : edgeCover q.1.1 s)
    (budget : CoverPlateau.score q.1.2 s ≤ q.2) (a : e.1 ∉ s) (b : e.2 ∉ s) :
    totalCost q - bestSaving q (bridges (complement q.1.1)) ≤ q.2 := by
  have fits : eligible q.1.1 e = true := eligible_iff.mpr
    ⟨fun he => (hit (e.1,e.1) he).elim a a,fun he => (hit (e.2,e.2) he).elim b b⟩
  have keeps : withoutEnds q.1.1 e ⊆ s := by
    intro x hx
    obtain ⟨live,apart⟩ := Finset.mem_sdiff.mp hx
    exact no_third_omission cut hit a b (List.mem_toFinset.mp live)
      (fun eq => apart (Finset.mem_insert.mpr (.inl eq)))
      (fun eq => apart (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq))))
  have enough : CoverPlateau.score q.1.2 (withoutEnds q.1.1 e) ≤ q.2 :=
    (Finset.sum_le_sum_of_subset (f := readWeight q.1.2) keeps).trans budget
  have bridgeCost := (pair_score (mem_bridges.mp cut).1 fits).trans_le enough
  exact (Nat.sub_le_sub_left (saving_le_best cut) _).trans bridgeCost

theorem after_bridges_exact (q : WeightedQuery) (nonempty : blocks q.1.1 ≠ [])
    (tooFar : ¬ totalCost q - bestSaving q (bridges (complement q.1.1)) ≤ q.2) :
    weightedWithin q ↔ ∃ part ∈ blocks q.1.1,
      reserve q (totalCost q) part ≤ q.2 ∧ weightedWithin (reduced q (totalCost q) part) := by
  constructor
  · rintro ⟨s,hit,budget⟩
    by_cases all : ∀ v ∈ vertices q.1.1, v ∈ s
    · obtain ⟨part,member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨part,member,ComplementJoin.restrict_cover_of_part (block_active member) (block_nodup member)
        hit budget (fun v hv => all v (IndependentJoin.mem_outside.mp (List.mem_toFinset.mp hv)).1)⟩
    · push Not at all
      obtain ⟨x,active,missing⟩ := all
      have found : x ∈ (blocks q.1.1).flatten.toFinset := (blocks_cover q.1.1).symm ▸ List.mem_toFinset.mpr active
      obtain ⟨part,member,here⟩ := List.mem_flatten.mp (List.mem_toFinset.mp found)
      refine ⟨part,member,ComplementJoin.restrict_cover_of_part (block_active member) (block_nodup member)
        hit budget ?_⟩
      intro y hy
      by_contra absent
      have cuts := cross_missing_is_bridge member here (List.mem_toFinset.mp hy) (missing_link hit missing absent)
      exact cuts.elim (fun br => tooFar (omitting_bridge_affords br hit budget missing absent))
        (fun br => tooFar (omitting_bridge_affords br hit budget absent missing))
  · rintro ⟨part,member,affordable,residual⟩
    exact ComplementJoin.restore_cover_of_part (block_active member) (block_nodup member) affordable residual

def planAfter (q : WeightedQuery) (total : Nat) (h cuts : Edges) : Option (List WeightedQuery) :=
  if total - bestSaving q cuts ≤ q.2 then some [IndependentJoin.accepted]
  else ComplementJoin.planWith q total (blocksAfter q.1.1 h cuts)

def plan (q : WeightedQuery) : Option (List WeightedQuery) :=
  let h := complement q.1.1
  planAfter q (totalCost q) h (bridges h)

set_option maxHeartbeats 900000 in
theorem plan_exact {q : WeightedQuery} {ps : List WeightedQuery} (found : plan q = some ps) :
    (∃ r ∈ ps, weightedWithin r) ↔ weightedWithin q := by
  unfold plan planAfter at found
  dsimp only at found
  split at found
  · rename_i cheap
    obtain rfl := Option.some.inj found.symm
    exact ⟨fun _ => best_affords cheap,fun _ => ⟨_,List.mem_cons_self ..,ComplementJoin.empty_within rfl⟩⟩
  · rename_i costly
    unfold ComplementJoin.planWith at found
    split at found
    · contradiction
    · rename_i many
      have nonempty : blocks q.1.1 ≠ [] := fun empty => many (by
        change (blocks q.1.1).length ≤ 1
        simp [empty])
      obtain rfl := Option.some.inj found.symm
      rw [after_bridges_exact q nonempty costly]
      constructor
      · rintro ⟨r,mem,yes⟩
        obtain ⟨part,hp,quote⟩ := List.mem_filterMap.mp mem
        exact ⟨part,hp,(ComplementJoin.quote_exact q part).mp ⟨r,quote,yes⟩⟩
      · rintro ⟨part,hp,affordable,n⟩
        obtain ⟨r,h',yes⟩ := (ComplementJoin.quote_exact q part).mpr ⟨affordable,n⟩
        exact ⟨r,List.mem_filterMap.mpr ⟨part,hp,h'⟩,yes⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge
