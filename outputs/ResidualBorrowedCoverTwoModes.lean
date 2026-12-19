import ResidualBorrowedCoverInterfaceScreeningNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000

abbrev Modes := Option (List Job) × Option (List Job)

def useMode (m : Modes) (b : Bool) : Option (List Job) :=
  if b then m.2 else m.1

def avoiding (live banned : List Job) : List Job :=
  live.filter fun j => !banned.contains j

def fullPick (n : Nat) (live : List Job) : Option (List Job) :=
  let best := maximum live
  if best.length == n then some best else none

def alternate (n : Nat) (live first : List Job) : Option (List Job) :=
  first.findSome? fun a => fullPick n (avoiding live [a])

def hasThird (n : Nat) (live first second : List Job) : Bool :=
  first.any fun a => second.any fun b => (fullPick n (avoiding live [a,b])).isSome

def classifyModes (n : Nat) (live : List Job) : Option Modes :=
  match fullPick n live with
  | none => some (none,none)
  | some first =>
    match alternate n live first with
    | none => some (some first,none)
    | some second =>
      if hasThird n live first second then none else some (some first,some second)

def SameJobs (xs ys : List Job) : Prop := ∀ j, j ∈ xs ↔ j ∈ ys

private theorem subset_exact {left : List Clause'} {live xs ys : List Job}
    (first : Full left live xs) (second : Full left live ys) (sub : xs ⊆ ys) :
    SameJobs xs ys := by
  have firstDistinct := List.Nodup.of_map leftKey first.leftUnique
  have secondDistinct := List.Nodup.of_map leftKey second.leftUnique
  have within : xs.toFinset ⊆ ys.toFinset :=
    fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  have counts : xs.toFinset.card = ys.toFinset.card := by
    rw [List.toFinset_card_of_nodup firstDistinct,List.toFinset_card_of_nodup secondDistinct,
      first.count,second.count]
  have same := Finset.eq_of_subset_of_card_le within counts.ge
  intro j
  calc
    j ∈ xs ↔ j ∈ xs.toFinset := List.mem_toFinset.symm
    _ ↔ j ∈ ys.toFinset := by rw [same]
    _ ↔ j ∈ ys := List.mem_toFinset

theorem full_pick_sound {left : List Clause'} {live xs : List Job}
    (hit : fullPick left.length live = some xs) : Full left live xs := by
  unfold fullPick at hit
  dsimp only [] at hit
  split at hit
  next enough =>
    cases hit
    exact ⟨maximum_available,maximum_left _,maximum_right _,beq_iff_eq.mp enough⟩
  next => cases hit

theorem full_pick_none {left : List Clause'} {live : List Job}
    (scope : InScope left live) (empty : fullPick left.length live = none) :
    ¬ ∃ xs, Full left live xs := by
  rintro ⟨xs,found⟩
  have enough : ((maximum live).length == left.length) = true := (reaches_exact scope).mpr ⟨xs,found⟩
  simp only [fullPick,enough,ite_true,reduceCtorEq] at empty

theorem avoiding_exact {left : List Clause'} {live xs banned : List Job} :
    Full left (avoiding live banned) xs ↔ Full left live xs ∧ ∀ a ∈ banned, a ∉ xs := by
  constructor
  · intro found
    refine ⟨⟨fun _ hj => (List.mem_filter.mp (found.available hj)).1,
      found.leftUnique,found.rightUnique,found.count⟩,?_⟩
    intro a ha inXs
    have keep := (List.mem_filter.mp (found.available inXs)).2
    have denied := List.contains_iff_mem.mpr ha
    rw [denied] at keep
    cases keep
  · rintro ⟨found,avoids⟩
    refine ⟨?_,found.leftUnique,found.rightUnique,found.count⟩
    intro a ha
    have absent : banned.contains a = false :=
      Bool.eq_false_of_not_eq_true fun flag => avoids a (List.contains_iff_mem.mp flag) ha
    exact List.mem_filter.mpr ⟨found.available ha,by rw [absent]; rfl⟩

private theorem avoiding_scope {left : List Clause'} {live : List Job} (scope : InScope left live)
    (banned : List Job) : InScope left (avoiding live banned) :=
  fun j hj => scope j (List.mem_filter.mp hj).1

theorem alternate_sound {left : List Clause'} {live first second : List Job}
    (hit : alternate left.length live first = some second) :
    Full left live second ∧ ∃ a ∈ first, a ∉ second := by
  obtain ⟨_,a,_,decomposed,eq,_⟩ := List.findSome?_eq_some_iff.mp hit
  have ha : a ∈ first := by rw [decomposed]; simp
  have found := avoiding_exact.mp (full_pick_sound eq)
  exact ⟨found.1,a,ha,found.2 a (by simp)⟩

theorem no_alternate_covers {left : List Clause'} {live first xs : List Job}
    (scope : InScope left live) (firstFull : Full left live first) (full : Full left live xs)
    (hit : alternate left.length live first = none) : SameJobs first xs := by
  apply subset_exact firstFull full
  intro a ha
  by_contra absent
  have no := List.findSome?_eq_none_iff.mp hit a ha
  exact full_pick_none (avoiding_scope scope [a]) no
    ⟨xs,avoiding_exact.mpr ⟨full,by simpa using absent⟩⟩

theorem no_third_covers {left : List Clause'} {live first second xs : List Job}
    (scope : InScope left live) (firstFull : Full left live first) (secondFull : Full left live second)
    (full : Full left live xs) (hit : hasThird left.length live first second = false) :
    SameJobs first xs ∨ SameJobs second xs := by
  by_cases firstSub : first ⊆ xs
  · exact Or.inl (subset_exact firstFull full firstSub)
  · by_cases secondSub : second ⊆ xs
    · exact Or.inr (subset_exact secondFull full secondSub)
    · exfalso
      have missingA : ¬ ∀ a : Job, a ∈ first → a ∈ xs := firstSub
      have missingB : ¬ ∀ b : Job, b ∈ second → b ∈ xs := secondSub
      push Not at missingA missingB
      obtain ⟨a,ha,awayA⟩ := missingA
      obtain ⟨b,hb,awayB⟩ := missingB
      have noSome : (fullPick left.length (avoiding live [a,b])).isSome = false :=
        Bool.eq_false_of_not_eq_true fun yes =>
          Bool.false_ne_true (hit.symm.trans (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,yes⟩⟩))
      have no : fullPick left.length (avoiding live [a,b]) = none :=
        by cases result : fullPick left.length (avoiding live [a,b]) <;> simp_all
      exact full_pick_none (avoiding_scope scope [a,b]) no
        ⟨xs,avoiding_exact.mpr ⟨full,by simpa using And.intro awayA awayB⟩⟩

theorem modes_sound {left : List Clause'} {live xs : List Job} {m : Modes} {b : Bool}
    (reported : classifyModes left.length live = some m) (chosen : useMode m b = some xs) :
    Full left live xs := by
  unfold classifyModes at reported
  split at reported
  next noFirst =>
    cases reported
    cases b <;> cases chosen
  next first yesFirst =>
    split at reported
    next noSecond =>
      cases reported
      cases b with
      | false =>
        change some first = some xs at chosen
        cases chosen
        exact full_pick_sound yesFirst
      | true => cases chosen
    next second yesSecond =>
      split at reported
      next => cases reported
      next =>
        cases reported
        cases b with
        | false =>
          change some first = some xs at chosen
          cases chosen
          exact full_pick_sound yesFirst
        | true =>
          change some second = some xs at chosen
          cases chosen
          exact (alternate_sound yesSecond).1

theorem modes_cover {left : List Clause'} {live xs : List Job} {m : Modes}
    (scope : InScope left live) (reported : classifyModes left.length live = some m)
    (full : Full left live xs) :
    ∃ b picked, useMode m b = some picked ∧ SameJobs picked xs := by
  unfold classifyModes at reported
  split at reported
  next noFirst => exact (full_pick_none scope noFirst ⟨xs,full⟩).elim
  next first yesFirst =>
    have firstFull := full_pick_sound yesFirst
    split at reported
    next noSecond =>
      cases reported
      exact ⟨false,first,rfl,no_alternate_covers scope firstFull full noSecond⟩
    next second yesSecond =>
      split at reported
      next => cases reported
      next noThird =>
        cases reported
        have bit : hasThird left.length live first second = false :=
          Bool.eq_false_of_not_eq_true noThird
        rcases no_third_covers scope firstFull (alternate_sound yesSecond).1 full bit with a | b
        · exact ⟨false,first,rfl,a⟩
        · exact ⟨true,second,rfl,b⟩

theorem refuses_only_with_three {left : List Clause'} {live : List Job}
    (hit : classifyModes left.length live = none) :
    ∃ first second third, Full left live first ∧ Full left live second ∧ Full left live third ∧
      ¬ SameJobs first second ∧ ¬ SameJobs first third ∧ ¬ SameJobs second third := by
  unfold classifyModes at hit
  split at hit
  next => cases hit
  next first yesFirst =>
    split at hit
    next => cases hit
    next second yesSecond =>
      split at hit
      next yesThird =>
        obtain ⟨a,ha,row⟩ := List.any_eq_true.mp yesThird
        obtain ⟨b,hb,found⟩ := List.any_eq_true.mp row
        have ⟨secondFull,sep,sepFirst,outsideSecond⟩ := alternate_sound yesSecond
        cases chosen : fullPick left.length (avoiding live [a,b]) with
        | none => simp [chosen] at found
        | some third =>
          have ⟨thirdFull,missing⟩ := avoiding_exact.mp (full_pick_sound chosen)
          exact ⟨first,second,third,full_pick_sound yesFirst,secondFull,thirdFull,
            fun same => outsideSecond ((same sep).mp sepFirst),
            fun same => missing a (by simp) ((same a).mp ha),
            fun same => missing b (by simp) ((same b).mp hb)⟩
      next => cases hit

#print axioms full_pick_sound
#print axioms full_pick_none
#print axioms avoiding_exact
#print axioms alternate_sound
#print axioms no_alternate_covers
#print axioms no_third_covers
#print axioms modes_sound
#print axioms modes_cover
#print axioms refuses_only_with_three

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes
