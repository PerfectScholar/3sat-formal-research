import ResidualProbeSharedSeedPairCoverComplementSeparatorNative
import ResidualProbeSharedSeedPairCoverComplementSeparatorRank

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated

open Function
open ComplementSeparator (Input Split cuts input lobes offer mem_cuts tokens split_tokens_lt)
open CoverSeparator (remaining)
open DoubleCover.Tie.FixedPoint (Adjoins)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup_aliases representative)

abbrev Parts := List (List Nat)
abbrev State := Parts × Parts

private theorem remaining_exact {names cut : List Nat} {x : Nat} :
    x ∈ remaining names cut ↔ x ∈ names ∧ x ∉ cut := by
  simp [remaining,List.mem_filter]

theorem parts_nonempty {h : Edges} {names piece : List Nat} (member : piece ∈ CoverAdditive.parts h names) :
    piece ≠ [] := by
  rcases List.mem_append.mp member with active | isolated
  · obtain ⟨block,listed,rfl⟩ := List.mem_map.mp active
    let inner := CoverPlateau.inner h names
    obtain ⟨key,seen,rfl⟩ := List.mem_map.mp listed
    obtain ⟨row,present,eq⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
    obtain ⟨x,hx,same⟩ := List.mem_map.mp present
    have live : x ∈ vertices inner := hx
    have xkey : representative inner x = key := by
      unfold representative
      exact (lookup_aliases inner x).trans ((congrArg Prod.snd same).trans eq)
    obtain ⟨r,hr,fromSide⟩ := vertices_iff.mp live
    have first : representative inner r.1 = key :=
      fromSide.elim (fun e => e ▸ xkey)
        (fun e => (Components.edge_labels hr).trans (e ▸ xkey))
    have edge := Components.block_iff.mpr ⟨hr,first⟩
    exact List.ne_nil_of_mem (vertices_iff.mpr ⟨r,edge,.inl rfl⟩ :
      r.1 ∈ vertices (Components.block inner (aliases inner) key))
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp isolated
    simp

theorem lobe_length_sum {h : Edges} {names cut : List Nat} (unique : names.Nodup)
    (cutUnique : cut.Nodup) (sub : cut ⊆ names) :
    cut.length + ((lobes (h,names) cut).map List.length).sum = names.length := by
  let rest := remaining names cut
  have restUnique : rest.Nodup := unique.filter _
  have flatUnique : ((lobes (h,names) cut).flatten).Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun _ hp => CoverAdditive.parts_nodup hp,?_⟩
    exact (CoverAdditive.parts_separated (g := h) restUnique).imp fun apart =>
      fun _ a b => Finset.disjoint_left.mp apart.apart (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b)
  have sizes : ((lobes (h,names) cut).map List.length).sum = rest.length := by
    rw [← List.length_flatten,← List.toFinset_card_of_nodup flatUnique]
    change (CoverAdditive.parts h rest).flatten.toFinset.card = rest.length
    rw [CoverAdditive.parts_cover h rest,List.toFinset_card_of_nodup restUnique]
  rw [sizes,← List.toFinset_card_of_nodup cutUnique,← List.toFinset_card_of_nodup restUnique,
    ← List.toFinset_card_of_nodup unique,CoverSeparator.remaining_set]
  exact (Nat.add_comm ..).trans (Finset.card_sdiff_add_card_eq_card (fun _ hx =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))))

def pick (cap : Nat) (h : Edges) (names : List Nat) : Option Split :=
  (cuts cap names).findSome? (offer (h,names))

theorem pick_sound {cap : Nat} {h : Edges} {names : List Nat} {data : Split}
    (hit : pick cap h names = some data) :
    data.1 ∈ cuts cap names ∧ data.2 = lobes (h,names) data.1 ∧ 1 < data.2.length := by
  obtain ⟨cut,seen,test⟩ := List.exists_of_findSome?_eq_some hit
  unfold offer at test
  dsimp only at test
  split at test
  next enough =>
    obtain rfl := Option.some.inj test.symm
    exact ⟨seen,rfl,enough⟩
  next => contradiction

def refinePart (cap : Nat) (h : Edges) (names : List Nat) : Option Parts :=
  if cap < names.length then
    (pick cap h names).map fun data => data.2.map (data.1 ++ ·)
  else none

theorem refinement {cap : Nat} {h : Edges} {names : List Nat} {children : Parts}
    (found : refinePart cap h names = some children) :
    cap < names.length ∧ ∃ cut, cut ⊆ names ∧ cut.Nodup ∧ cut.length ≤ cap ∧
      1 < (lobes (h,names) cut).length ∧ children = (lobes (h,names) cut).map (cut ++ ·) := by
  unfold refinePart at found
  split at found
  next large =>
    cases selected : pick cap h names with
    | none => simp [selected] at found
    | some offer =>
      obtain ⟨chosen,shape,many⟩ := pick_sound selected
      obtain ⟨_,within,active,ordered⟩ := mem_cuts.mp chosen
      have all : children = offer.2.map (offer.1 ++ ·) := by simpa [selected] using found.symm
      exact ⟨large,offer.1,active,ordered.nodup,within,shape ▸ many,shape ▸ all⟩
  next => contradiction

private theorem lobe_names {h : Edges} {names cut part : List Nat}
    (member : part ∈ lobes (h,names) cut) : ∀ x ∈ part, x ∈ names ∧ x ∉ cut := by
  intro x hx
  have found : x ∈ (lobes (h,names) cut).flatten.toFinset :=
    List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨part,member,hx⟩)
  exact remaining_exact.mp (List.mem_toFinset.mp ((CoverAdditive.parts_cover h (remaining names cut)) ▸ found))

theorem lifted_shapes {h : Edges} {names cut : List Nat}
    (active : cut ⊆ names) (unique : cut.Nodup) {part : List Nat} (member : part ∈ lobes (h,names) cut) :
    (cut ++ part).Nodup ∧ cut ++ part ⊆ names := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨unique,CoverAdditive.parts_nodup member,?_⟩
    rintro x a _ b rfl
    exact (lobe_names member _ b).2 a
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => active h) (fun h => (lobe_names member _ h).1)

theorem refinement_keys {cap : Nat} {h : Edges} {names : List Nat} {children : Parts}
    (found : refinePart cap h names = some children) :
    ∀ part ∈ children, part.Nodup ∧ part ⊆ names := by
  obtain ⟨_,cut,active,unique,_,_,rfl⟩ := refinement found
  intro lifted member
  obtain ⟨part,ht,rfl⟩ := List.mem_map.mp member
  exact lifted_shapes active unique ht

def rank (cap : Nat) (pending : Parts) : Nat :=
  (pending.map fun names => tokens cap names.length).sum

theorem refinement_rank {cap : Nat} {h : Edges} {names : List Nat} {children : Parts}
    (unique : names.Nodup) (found : refinePart cap h names = some children) :
    rank cap children < tokens cap names.length := by
  obtain ⟨big,cut,active,cutUnique,within,many,rfl⟩ := refinement found
  let sizes := (lobes (h,names) cut).map List.length
  have positive : ∀ n ∈ sizes, 0 < n := by
    intro n hn
    obtain ⟨part,member,rfl⟩ := List.mem_map.mp hn
    exact List.length_pos_iff.mpr (parts_nonempty member)
  have sum : cut.length + sizes.sum = names.length := lobe_length_sum unique cutUnique active
  have count : 2 ≤ sizes.length := by
    simp only [sizes,List.length_map]
    exact many
  have major : cap < cut.length+sizes.sum := by rwa [sum]
  have bounded := split_tokens_lt cap cut.length within sizes positive major count
  rw [sum] at bounded
  simpa only [rank,sizes,List.map_map,Function.comp_def,List.length_append] using bounded

def initial (base : Input) : State := ([base.2.dedup],[])

def step (cap : Nat) (h : Edges) (s : State) : State :=
  match s.1 with
  | [] => s
  | part :: tail =>
    match refinePart cap h part with
    | none => (tail,part::s.2)
    | some children => (children ++ tail,s.2)

theorem step_empty {cap : Nat} {h : Edges} {s : State} (empty : s.1 = []) : step cap h s = s := by
  rcases s with ⟨pending,done⟩
  cases pending with
  | nil => rfl
  | cons first rest => contradiction

def fuel (cap : Nat) (base : Input) : Nat := tokens cap base.2.dedup.length

def withinKeys (base : Input) (s : State) : Prop :=
  ∀ part ∈ s.1 ++ s.2, part.Nodup ∧ part ⊆ base.2

theorem initial_keys (base : Input) : withinKeys base (initial base) := by
  intro part hp
  have same : part = base.2.dedup := by simpa [initial] using hp
  subst part
  exact ⟨List.nodup_dedup _,fun _ hx => List.mem_dedup.mp hx⟩

theorem step_keys {cap : Nat} {base : Input} {s : State} (old : withinKeys base s) :
    withinKeys base (step cap base.1 s) := by
  rcases s with ⟨pending,finished⟩
  cases pending with
  | nil => exact old
  | cons part tail =>
    have before (seen : part ∈ part::tail) : part.Nodup ∧ part ⊆ base.2 :=
      old part (List.mem_append_left _ seen)
    intro region mem
    cases result : refinePart cap base.1 part with
    | none =>
      simp only [step,result,List.mem_append,List.mem_cons] at mem
      rcases mem with tailMem | rfl | last
      · exact old region (List.mem_append_left _ (List.mem_cons_of_mem _ tailMem))
      · exact before (List.mem_cons_self ..)
      · exact old region (List.mem_append_right _ last)
    | some children =>
      simp only [step,result,List.mem_append] at mem
      rcases mem with (new | rest) | last
      · obtain ⟨nodup,sub⟩ := refinement_keys result region new
        exact ⟨nodup,fun _ hx => (before (List.mem_cons_self ..)).2 (sub hx)⟩
      · exact old region (List.mem_append_left _ (List.mem_cons_of_mem _ rest))
      · exact old region (List.mem_append_right _ last)

theorem rank_pos_of_pending {cap : Nat} {parts : Parts} (active : parts ≠ []) :
    0 < rank cap parts := by
  cases parts with
  | nil => contradiction
  | cons part tail =>
    exact (tokens_pos cap part.length).trans_le (Nat.le_add_right ..)

theorem length_le_rank (cap : Nat) (parts : Parts) : parts.length ≤ rank cap parts := by
  induction parts with
  | nil => simp [rank]
  | cons part tail ih =>
    have pos := tokens_pos cap part.length
    change tail.length+1 ≤ tokens cap part.length+rank cap tail
    omega

theorem step_rank {cap : Nat} {base : Input} {s : State} (valid : withinKeys base s)
    (active : s.1 ≠ []) : rank cap (step cap base.1 s).1 < rank cap s.1 := by
  rcases s with ⟨pending,finished⟩
  cases pending with
  | nil => contradiction
  | cons part tail =>
    have unique := (valid part (List.mem_append_left _ (List.mem_cons_self ..))).1
    simp only [step]
    split
    · have pos := tokens_pos cap part.length
      change rank cap tail < tokens cap part.length + rank cap tail
      omega
    · rename_i children offered
      have cheaper := refinement_rank unique offered
      simp only [rank,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at cheaper ⊢
      omega

theorem step_capacity {cap : Nat} {base : Input} {s : State} (valid : withinKeys base s) :
    rank cap (step cap base.1 s).1 + (step cap base.1 s).2.length ≤ rank cap s.1 + s.2.length := by
  rcases s with ⟨pending,done⟩
  cases pending with
  | nil => exact le_rfl
  | cons part tail =>
    cases issued : refinePart cap base.1 part with
    | none =>
      have enough := tokens_pos cap part.length
      simp only [step,issued,rank,List.map_cons,List.sum_cons,List.length_cons]
      omega
    | some next =>
      have less := step_rank (cap := cap) valid (by simp)
      simp only [step,issued] at less ⊢
      omega

def run (cap : Nat) (base : Input) : State :=
  (step cap base.1)^[fuel cap base] (initial base)

theorem iterate_bounds (cap : Nat) (base : Input) (t : Nat) :
    let s := (step cap base.1)^[t] (initial base)
    withinKeys base s ∧ rank cap s.1 + s.2.length ≤ fuel cap base ∧
      rank cap s.1 ≤ fuel cap base-t := by
  induction t with
  | zero => exact ⟨initial_keys _,by simp [initial,rank,fuel],by simp [initial,rank,fuel]⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨valid,total,current⟩ := ih
    refine ⟨step_keys valid,(step_capacity valid).trans total,?_⟩
    by_cases empty : ((step cap base.1)^[t] (initial base)).1 = []
    · have stable := step_empty (cap := cap) (h := base.1) empty
      rw [stable,empty]
      exact Nat.zero_le _
    · have lower := step_rank (cap := cap) valid empty
      omega

theorem run_finishes (cap : Nat) (base : Input) : (run cap base).1 = [] := by
  by_contra live
  have positive := rank_pos_of_pending (cap := cap) live
  have finished := (iterate_bounds cap base (fuel cap base)).2.2
  change rank cap (run cap base).1 ≤ fuel cap base-fuel cap base at finished
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated
