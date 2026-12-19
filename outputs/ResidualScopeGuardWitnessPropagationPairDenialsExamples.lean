import ResidualScopeGuardWitnessPropagationPairDenials
import ResidualScopeGuardWitnessPropagationSignalsExamples
import BinaryCoreSummary

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials.Examples

open Cslib.Logic.PL Cslib.Complexity

theorem resolves_two_guards :
    project Signals.Examples.twoGuardBoard = some [[(2,true),(3,true)],[(2,true),(3,false)],[(2,false),(3,true)]] := by
  decide +kernel

def complementary : CNF Nat :=
  [[(2,true),(0,false)],[(3,true),(0,false)],[(2,false),(3,false),(1,false)],[(0,true),(1,true)]]

def complementaryBoard : Board := complementary.map (part [0,1])

theorem whole_denial_releases :
    compile (complementary,[0,1]) = some complementaryBoard ∧ Signals.project complementaryBoard = none ∧
      project complementaryBoard = some [] := by
  decide +kernel

def partialConflict : CNF Nat :=
  [[(2,true),(0,false)],[(3,true),(0,false)],[(4,true),(0,false)],[(0,true)],[(2,false)]]

def partialBoard : Board := partialConflict.map (part [0])

theorem partial_conflict_refutes :
    compile (partialConflict,[0]) = some partialBoard ∧ project partialBoard = none ∧
      TwoSAT.solve (consequences (partialBoard,catalog partialBoard)) = false := by
  decide +kernel

def threeOr : CNF Nat := [[(2,true),(3,true),(0,false)],[(4,true),(0,true),(1,false)],[(1,true)]]

def threeOrBoard : Board := threeOr.map (part [0,1])

theorem three_or_exact (a : Nat → Bool) :
    (∃ u : Nat → Bool, (∀ v, v ∉ ([0,1] : List Nat) → u v = a v) ∧ threeOr.eval u = true) ↔
      a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  constructor
  · rintro ⟨u,same,model⟩
    have all : (a 2 = true ∨ a 3 = true ∨ u 0 = false) ∧
        (a 4 = true ∨ u 0 = true ∨ u 1 = false) ∧ u 1 = true := by
      simpa [threeOr,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,or_assoc,and_assoc,
        same 2 (by decide),same 3 (by decide),same 4 (by decide)] using model
    rcases all with ⟨h,k,on⟩
    rcases h with l | r | off
    · exact .inl l
    · exact .inr (.inl r)
    · exact .inr (.inr (by simpa [off,on] using k))
  · intro success
    let u (v : Nat) : Bool := if v = 0 then a 2 || a 3 else if v = 1 then true else a v
    refine ⟨u,fun v off => ?_,?_⟩
    · have z : v ≠ 0 := fun eq => off (by simp [eq])
      have o : v ≠ 1 := fun eq => off (by simp [eq])
      simp [u,z,o]
    · cases h : a 2 <;> cases k : a 3 <;> cases j : a 4 <;> simp_all
        [threeOr,u,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil]

theorem no_binary_with_auxiliary (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 2) :
    ¬ ∀ a : Nat → Bool,
      (∃ u : Nat → Bool, u 2 = a 2 ∧ u 3 = a 3 ∧ u 4 = a 4 ∧ f.eval u = true) ↔
        a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  intro represents
  let only (x v : Nat) : Bool := v == x
  obtain ⟨x,x₂,x₃,x₄,first⟩ := (represents (only 2)).mpr (by simp [only])
  obtain ⟨y,y₂,y₃,y₄,second⟩ := (represents (only 3)).mpr (by simp [only])
  obtain ⟨z,z₂,z₃,z₄,third⟩ := (represents (only 4)).mpr (by simp [only])
  let majority (v : Nat) := BoundaryStates.majority (x v) (y v) (z v)
  have model : f.eval majority = true := BinaryCoreSummary.widthTwo_majority f width x y z first second third
  have impossible := (represents majority).mp ⟨majority,rfl,rfl,rfl,model⟩
  simp [majority,BoundaryStates.majority,only,x₂,x₃,x₄,y₂,y₃,y₄,z₂,z₃,z₄] at impossible

theorem no_binary_projection (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 2) :
    ¬ ∀ a : Nat → Bool, f.eval a = true ↔
      ∃ u : Nat → Bool, (∀ v, v ∉ ([0,1] : List Nat) → u v = a v) ∧ threeOr.eval u = true := by
  intro represents
  apply no_binary_with_auxiliary f width
  intro a
  constructor
  · rintro ⟨u,h₂,h₃,h₄,model⟩
    simpa [h₂,h₃,h₄] using (three_or_exact u).mp ((represents u).mp model)
  · intro yes
    exact ⟨a,rfl,rfl,rfl,(represents a).mpr ((three_or_exact a).mpr yes)⟩

theorem three_or_declines : compile (threeOr,[0,1]) = some threeOrBoard ∧ project threeOrBoard = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials.Examples
