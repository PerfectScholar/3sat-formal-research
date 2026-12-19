import ResidualProbeSharedSeedPairDoubleCoverSurplusNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Pivot (drop Exact)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint

theorem folded_name {g : Edges} {b : Block} {x : Nat} (live : x ∈ vertices (fold g b)) :
    x = b.1 ∨ (x ∈ vertices g ∧ x ∉ b.2.1 ∧ x ∉ b.2.2) := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp live
  obtain ⟨f,used,rfl⟩ := List.mem_map.mp he
  obtain ⟨present,left,right⟩ := Pivot.drop_iff.mp used
  have classify {v : Nat} (active : v ∈ vertices g) (outside : v ∉ b.2.1) :
      rename b v = b.1 ∨ (rename b v ∈ vertices g ∧ rename b v ∉ b.2.1 ∧ rename b v ∉ b.2.2) := by
    by_cases head : v ∈ b.2.2
    · exact .inl (by simp [rename,head])
    · have data : v ∈ vertices g ∧ v ∉ b.2.1 ∧ v ∉ b.2.2 := ⟨active,outside,head⟩
      exact .inr (by simpa [rename,head] using data)
  rcases side with rfl | rfl
  · exact classify (vertices_iff.mpr ⟨f,present,.inl rfl⟩) left
  · exact classify (vertices_iff.mpr ⟨f,present,.inr rfl⟩) right

theorem folded_active {g : Edges} {b : Block} (ok : Good g b) : vertices (fold g b) ⊆ vertices g := by
  intro x live
  rcases folded_name live with rfl | ⟨use,_,_⟩
  · exact ok.sideLive ok.anchor
  · exact use

theorem fold_shrinks_by_twice_side {g : Edges} {b : Block} (ok : Good g b) :
    (vertices (fold g b)).length+2*b.2.1.length ≤ (vertices g).length := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let gone := I.erase b.1 ∪ H
  let out := (vertices (fold g b)).toFinset
  let all := (vertices g).toFinset
  have away : Disjoint out gone := by
    apply Finset.disjoint_left.mpr
    intro x hx hg
    rcases folded_name (List.mem_toFinset.mp hx) with rfl | ⟨_,a,c⟩
    · rcases Finset.mem_union.mp hg with h | h
      · exact (Finset.mem_erase.mp h).1 rfl
      · exact Finset.disjoint_left.mp ok.apart (List.mem_toFinset.mpr ok.anchor) h
    · exact (Finset.mem_union.mp hg).elim
        (fun h => a (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))) (fun h => c (List.mem_toFinset.mp h))
  have active : out ∪ gone ⊆ all := by
    refine Finset.union_subset (fun _ hx => List.mem_toFinset.mpr (folded_active ok (List.mem_toFinset.mp hx))) ?_
    intro x hx
    rcases Finset.mem_union.mp hx with side | head
    · exact List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp (Finset.mem_of_mem_erase side)))
    · exact List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp head))
  have count := Finset.card_le_card active
  have iCount : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have hCount : H.card = b.2.1.length+1 := (List.toFinset_card_of_nodup ok.headUnique).trans ok.oneExtra
  have erased := Finset.card_erase_add_one (show b.1 ∈ I from List.mem_toFinset.mpr ok.anchor)
  have regions : Disjoint (I.erase b.1) H := ok.apart.mono (Finset.erase_subset _ _) (fun _ h => h)
  have goneCount : gone.card = 2*b.2.1.length := by
    change (I.erase b.1 ∪ H).card = _
    rw [Finset.card_union_of_disjoint regions,hCount]
    omega
  have outCount : out.card = (vertices (fold g b)).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have allCount : all.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  rwa [Finset.card_union_of_disjoint away,outCount,goneCount,allCount] at count

theorem fold_rule {g : Edges} {b : Block} (ok : Good g b) (fixed : Tie.pick g = none) :
    Leaves.Closure.Joint.Rule g (fold g b,b.2.1.length) := by
  have positive : 0 < b.2.1.length := List.length_pos_iff.mpr (fun empty => by
    have anchor := ok.anchor
    simp [empty] at anchor)
  refine ⟨by simpa [fold,drop] using List.length_filter_le (fun e : Nat × Nat =>
    !(b.2.1.contains e.1 || b.2.1.contains e.2)) g,folded_active ok,?_,
    positive,fold_exact ok (surplus_one_of_fixed fixed)⟩
  have shrinks := fold_shrinks_by_twice_side ok
  change (vertices (fold g b)).length+b.2.1.length ≤ _
  omega

def foldStep (g : Edges) : Option Packet :=
  (discover g).map fun b => (fold g b,b.2.1.length)

def reduce (g : Edges) : Option Packet := (Tie.extra g).orElse (fun _ => foldStep g)

theorem reduce_valid : Neighborhood.ValidRule reduce := by
  intro g p found
  cases h : Tie.extra g with
  | some q => exact Tie.extra_rule (by simpa [reduce,h] using found)
  | none =>
    have mapped : (discover g).map (fun b => (fold g b,b.2.1.length)) = some p := by simpa [reduce,h,foldStep] using found
    obtain ⟨b,used,rfl⟩ := Option.map_eq_some_iff.mp mapped
    obtain ⟨shape,fixed⟩ := discovered_good used
    exact fold_rule shape fixed

theorem reduce_none_iff_margin_two (g : Edges) : reduce g = none ↔ SurplusAtLeast g 2 := by
  cases h : Tie.pick g with
  | none =>
    unfold reduce Tie.extra foldStep
    simp only [h,Option.map_none,Option.orElse_none,Option.map_eq_none_iff]
    exact stops_at_margin_two h
  | some v =>
    have no : ¬SurplusAtLeast g 2 := by
      intro surplus
      have smaller : SurplusAtLeast g 1 := by
        intro i head nonempty iIn hIn apart links
        have gap := surplus nonempty iIn hIn apart links
        omega
      have fixed := (checked_one_iff_fixed g).mp ((margin_check_exact g 1).mpr smaller)
      simp [h] at fixed
    simp [reduce,Tie.extra,h,no]

def close (g : Edges) : Packet := Neighborhood.run reduce g

theorem close_margin_two (g : Edges) : SurplusAtLeast (close g).1 2 :=
  (reduce_none_iff_margin_two _).mp (Neighborhood.run_stops reduce_valid g)

theorem close_exact {g : Edges} {n : Nat} (best : Exact (close g).1 n) : Exact g ((close g).2+n) :=
  Neighborhood.run_exact reduce_valid best

theorem close_budget_exact (q : Tie.FixedPoint.Query) : Tie.FixedPoint.within q ↔
    (close q.1).2 ≤ q.2 ∧ Tie.FixedPoint.within ((close q.1).1,q.2-(close q.1).2) := by
  obtain ⟨n,rest⟩ := Pendant.exact_exists (close q.1).1
  change Tie.FixedPoint.within (q.1,q.2) ↔ _
  rw [Pendant.within_cost (close_exact rest),Pendant.within_cost rest]
  omega

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Z := encPair N (encPair Ns Ns)
private abbrev P := encPair Es U
private abbrev O := encOption P

theorem fold_step_poly : ComputableInPolyTime foldStep Es O :=
  optionMapWithInput (f := fun g b => (fold g b,b.2.1.length)) discover_poly
    (fold_poly.prod ((length_list N).comp (snd Es Z).snd'.fst'))

theorem reduce_poly : ComputableInPolyTime reduce Es O := by
  have run := optionElimWithInput (body := fun (_ : Edges) p => some p) Tie.extra_poly fold_step_poly
    ((optionSome P).comp (snd Es P))
  exact run.of_enc_eq (fun g => by cases h : Tie.extra g <;> simp [reduce,h])

theorem close_poly : ComputableInPolyTime close Es P := Neighborhood.run_poly reduce_poly reduce_valid

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
