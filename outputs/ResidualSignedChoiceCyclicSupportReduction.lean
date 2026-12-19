import ResidualSignedChoiceCyclicSupport

/-! The two-match cover preserves the entire signed search on the fixed row set. -/
namespace CanonicalResidual.SignedChoice.CyclicSupport

open Cslib.Logic.PL Equiv

variable {α : Type*}

def incidence (rows : α → Clause α) (v r : α) : Prop := ∃ b : Bool,(v,b) ∈ rows r

def Carries (rows : α → Clause α) (a : α → Bool) (p : Perm α) : Prop :=
  ∀ v, (v,a v) ∈ rows (p v)

theorem complete_relative_compile [Fintype α] (rows : α → Clause α) (rest : CNF α) (next : Perm α)
    (orbits : Alternating.Orbits next) (low high : α → Bool)
    (lowAt : ∀ v,(v,low v) ∈ rows v) (highAt : ∀ v,(v,high v) ∈ rows (next v))
    (singleSign : ∀ v r b c, (v,b) ∈ rows r → (v,c) ∈ rows r → b = c)
    (complete : ∀ v r, Allowed (incidence rows) v r → r = v ∨ r = next v) :
    (Alternating.cycleFormula orbits.rep low high rest).Satisfiable ↔
      ∃ a : α → Bool, ∃ p : Perm α, Carries rows a p ∧ rest.eval a = true := by
  rw [Alternating.cycle_satisfiable_iff]
  constructor
  · rintro ⟨orient,consistent,yes⟩
    let pick := Alternating.chosenRow id next orient
    have injective : Function.Injective pick :=
      (Alternating.injective_iff_consistent Function.injective_id next orient).mpr consistent
    let p := Equiv.ofBijective pick ⟨injective,Finite.surjective_of_injective injective⟩
    refine ⟨Alternating.chosenValue low high orient,p,fun v => ?_,yes⟩
    change (v,Alternating.chosenValue low high orient v) ∈ rows (pick v)
    cases h : orient v
    · simpa [pick,Alternating.chosenRow,Alternating.chosenValue,h] using lowAt v
    · simpa [pick,Alternating.chosenRow,Alternating.chosenValue,h] using highAt v
  · rintro ⟨a,p,carries,solved⟩
    have valid (v : α) : incidence rows v (p v) := ⟨a v,carries v⟩
    obtain ⟨orient,consistent,mixed⟩ := covered_permutations_are_mixes complete valid
    have exactValues : Alternating.chosenValue low high orient = a := by
      funext v
      have position := congrFun mixed v
      cases h : orient v
      · have atIdentity : v = p v := by simpa [Alternating.chosenRow,h] using position
        have pinned := (congrArg (fun r => (v,a v) ∈ rows r) atIdentity.symm).mp (carries v)
        simpa [Alternating.chosenValue,h] using singleSign v v (low v) (a v) (lowAt v) pinned
      · have atSwitch : next v = p v := by simpa [Alternating.chosenRow,h] using position
        have pinned := (congrArg (fun r => (v,a v) ∈ rows r) atSwitch.symm).mp (carries v)
        simpa [Alternating.chosenValue,h] using singleSign v (next v) (high v) (a v) (highAt v) pinned
    exact ⟨orient,consistent,exactValues.symm ▸ solved⟩

end CanonicalResidual.SignedChoice.CyclicSupport
