import ResidualProbeSharedSeedPairCoverSeparatorPacking

/-! Feed the union of disjoint packets directly to cached cover replay. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing

open Cslib.Logic.PL Cslib.Complexity
open CoverSeparator (Checked Plan cacheAt screen)
open CoverPlateau (minFold listScore)
open TwinQuotient (WeightedQuery weightedWithin)

def rounds (q : WeightedQuery) : Nat := widthAt (vertices q.1.1).length

def budget (cap : Nat) (q : WeightedQuery) : Nat := ((vertices q.1.1).length+1)^(cap+1)

theorem width_budget {cap : Nat} {q : WeightedQuery} {width : Nat}
    (small : width ≤ rounds q*(cap+1)) :
    2^width ≤ budget cap q := by
  have bound := (widthAt_policy (vertices q.1.1).length (rounds q)).mp le_rfl
  calc
    2^width ≤ 2^(rounds q*(cap+1)) := Nat.pow_le_pow_right (by decide) small
    _ = (2^rounds q)^(cap+1) := pow_mul ..
    _ ≤ budget cap q := Nat.pow_le_pow_left bound _

def build (cap : Nat) (q : WeightedQuery) : Option Plan :=
  let names := vertices q.1.1
  (greedyCut (rounds q) cap q.1.1 names).elim none (cacheAt cap q names)

def replayPacked (cap : Nat) (q : WeightedQuery) (p : Plan) : Nat :=
  minFold (guardedPrices (budget cap q) q p) (listScore q.1.2 (vertices q.1.1).dedup)

def run (cap : Nat) (q : WeightedQuery) : Option Bool :=
  (build cap q).map fun p => decide (replayPacked cap q p ≤ q.2)

theorem build_checked {cap : Nat} {q : WeightedQuery} {p : Plan} (built : build cap q = some p) :
    Checked q (vertices q.1.1) (rounds q*(cap+1)) cap p := by
  let names := vertices q.1.1
  cases selected : greedyCut (rounds q) cap q.1.1 names with
  | none => simp [build,names,selected] at built
  | some cut =>
    obtain ⟨_,inside,within,_⟩ := greedyCut_some selected
    have compiled : cacheAt cap q names cut = some p := by simpa [build,names,selected] using built
    cases cached : CoverAdditive.compile cap q (CoverSeparator.remaining names cut.dedup) with
    | none => simp [CoverSeparator.cacheAt,cached] at compiled
    | some factors =>
      have eq : ((cut.dedup,CoverSeparator.retained q.1.1 names cut.dedup),factors) = p := by
        simpa [CoverSeparator.cacheAt,cached] using compiled
      rw [← eq]
      exact ⟨fun _ hx => inside (List.mem_dedup.mp hx),List.nodup_dedup _,
        (List.dedup_sublist cut).length_le.trans within,rfl,cached⟩

theorem run_exact {cap : Nat} {q : WeightedQuery} {answer : Bool} (h : run cap q = some answer) :
    answer = true ↔ weightedWithin q := by
  cases found : build cap q with
  | none => simp [run,found] at h
  | some p =>
    have eq : decide (replayPacked cap q p ≤ q.2) = answer := by simpa [run,found] using h
    have checked := build_checked found
    rw [← eq,decide_eq_true_eq]
    exact guardedWhole_exact checked (width_budget checked.widthOK)

theorem build_isSome (cap : Nat) (q : WeightedQuery) :
    (build cap q).isSome = (greedyCut (rounds q) cap q.1.1 (vertices q.1.1)).isSome := by
  cases selected : greedyCut (rounds q) cap q.1.1 (vertices q.1.1) with
  | none => simp [build,selected]
  | some cut =>
    have good := (greedyCut_some selected).2.2.2
    simp only [build,selected,Option.elim_some,CoverSeparator.cacheAt_screen,good,Option.isSome_some]

theorem run_none {cap : Nat} {q : WeightedQuery} :
    run cap q = none ↔ greedyCut (rounds q) cap q.1.1 (vertices q.1.1) = none := by
  have empty {A : Type} (opt : Option A) : opt.isSome = false ↔ opt = none := by
    cases opt <;> simp
  rw [run,Option.map_eq_none_iff,← empty,build_isSome,empty]

theorem run_lower {cap : Nat} {q : WeightedQuery} {cut : List Nat}
    (failed : run cap q = none) (valid : screen cap q.1.1 (vertices q.1.1) cut = true) :
    rounds q+1 ≤ cut.toFinset.card :=
  greedyCut_lower (run_none.mp failed) valid

theorem run_extends {cap : Nat} {q : WeightedQuery} {answer : Bool}
    (old : SeparatorWitness.run cap q = some answer) : run cap q = some answer := by
  cases found : run cap q with
  | none =>
    have oldNone : SeparatorWitness.run cap q = none := SeparatorWitness.run_none.mpr (by
      intro cut _ size
      cases good : screen cap q.1.1 (vertices q.1.1) cut with
      | false => rfl
      | true =>
        have lower := run_lower found good
        have within : cut.length ≤ rounds q := (widthAt_policy (vertices q.1.1).length _).mpr size
        have card := List.toFinset_card_le cut
        omega)
    exact (Option.some_ne_none _ (old.symm.trans oldNone)).elim
  | some b =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((run_exact found).trans (SeparatorWitness.run_exact old).symm))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing
