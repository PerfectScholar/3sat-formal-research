import ResidualProbeSharedSeedSearchWitness

/-! Compare two seed searches with the same group count, arity, and budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Grouped (Groups)

theorem disjoint_hits_lower {n m : Nat} {s : Finset Nat} (present : hits (Grouped.disjointGroups n m) s) : n ≤ s.card := by
  have accepted : Grouped.check (Grouped.disjointGroups n m) (Grouped.externalPins s.toList) = true := by
    apply Grouped.check_external_iff.mpr
    simpa only [hits,Finset.mem_toList] using present
  obtain ⟨w,included⟩ := Grouped.check_choice_iff.mp accepted
  have size := Finset.card_le_card included
  rwa [Grouped.label_card,Grouped.external_pins_card,Finset.toList_toFinset] at size

def allowed : List Nat := [0,1,2,3,4,5]
def separated : Groups := [[0,1],[2,3],[4,5]]
def overlap : Groups := [[0,1],[1,2],[0,2]]

def hitsCheck (gs : Groups) (s : Finset Nat) : Bool := gs.all (fun group => group.any fun v => decide (v ∈ s))

theorem hits_check_eq {gs : Groups} {s : Finset Nat} : hitsCheck gs s = true ↔ hits gs s := by
  simp [hitsCheck,hits,List.all_eq_true,List.any_eq_true]

/-- Exhaustive finite replay used only for the six-name controls. -/
def fixtureCheck (gs : Groups) (k : Nat) : Bool :=
  decide (∃ s ∈ allowed.toFinset.powerset,s.card ≤ k ∧ hitsCheck gs s = true)

theorem fixture_correct (gs : Groups) (k : Nat) : fixtureCheck gs k = true ↔ grouped gs allowed k ∈ SmallRefutation := by
  rw [grouped_iff]
  simp only [fixtureCheck,decide_eq_true_eq,Finset.mem_powerset,hits_check_eq]
  constructor
  · rintro ⟨s,within,size,valid⟩
    exact ⟨s,fun _ h => List.mem_toFinset.mp (within h),size,valid⟩
  · rintro ⟨s,within,size,valid⟩
    exact ⟨s,fun _ h => List.mem_toFinset.mpr (within _ h),size,valid⟩

theorem fixture_budgets :
    fixtureCheck separated 2 = false ∧ fixtureCheck separated 3 = true ∧
      fixtureCheck overlap 1 = false ∧ fixtureCheck overlap 2 = true := by
  decide +kernel

theorem fixture_bounds : grouped separated allowed 2 ∉ SmallRefutation ∧ grouped separated allowed 3 ∈ SmallRefutation ∧
    grouped overlap allowed 1 ∉ SmallRefutation ∧ grouped overlap allowed 2 ∈ SmallRefutation := by
  obtain ⟨apartTwo,apartThree,meetOne,meetTwo⟩ := fixture_budgets
  exact ⟨fun h => Bool.false_ne_true (apartTwo.symm.trans ((fixture_correct ..).mpr h)),
    (fixture_correct ..).mp apartThree,fun h => Bool.false_ne_true (meetOne.symm.trans ((fixture_correct ..).mpr h)),
    (fixture_correct ..).mp meetTwo⟩

def overlapGraph : Graph := ⟨allowed,[(0,1),(1,2),(0,2),(3,3),(4,9)]⟩

theorem overlap_group_replay : graphGroups overlapGraph = overlap := by decide +kernel

theorem overlap_reduction_replays :
    checkWitness (reduction ⟨overlapGraph,2⟩,[name 0,name 1]) = true ∧
      reduction ⟨overlapGraph,7⟩ = noInstance := by
  decide +kernel

/-- An exhaustive decider used only to replay the conditional witness routine. -/
def replayDecider (x : Instance) : Bool := x.2.1.dedup.sublists.any (fun s => checkWitness (x,s))

set_option maxHeartbeats 2000000 in
theorem replay_find_seed :
    findSeed replayDecider (grouped overlap allowed 2) = some [name 1,name 2] ∧
    findSeed replayDecider (grouped separated allowed 2) = none := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.Coverage
