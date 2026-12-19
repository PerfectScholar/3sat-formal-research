import ResidualAffineCoverGuard

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Controls

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (select)

def gate (side : Bool) : Eqn := ⟨[0,5],side⟩

def bank (side lastDenial : Bool) : List Equations :=
  [[gate side,⟨[1,2],false⟩],[gate side,⟨[2,3],false⟩],
   [gate side,⟨[3,4],false⟩],[gate side,⟨[1,4],lastDenial⟩]]

def cycle (lastDenial : Bool) : Query := ([],bank false true ++ bank true lastDenial)

def firstPair : Pair := ([gate false,⟨[1,2],false⟩],[gate false,⟨[2,3],false⟩])

theorem single_closure_and_leaf_stall :
    AffineCoverClosure.pick (cycle true) = none ∧ AffineCoverClosure.pick (cycle false) = none ∧
      AffineCoverLeaf.leaf (cycle true) = none ∧ AffineCoverLeaf.leaf (cycle false) = none := by
  decide +kernel

theorem guard_cuts_change_with_one_sign :
    impossible (cycle true) [gate false] = true ∧ impossible (cycle false) [gate false] = true ∧
      impossible (cycle true) [gate true] = true ∧ impossible (cycle false) [gate true] = false := by
  decide +kernel

theorem pair_union_is_not_affine :
    ¬ ∃ f : Equations,∀ a : Assignment,f.Holds a ↔ firstPair.1.Holds a ∨ firstPair.2.Holds a := by
  let zero : Assignment := fun _ => false
  let left : Assignment := fun v => v == 1
  let right : Assignment := fun v => v == 3
  rintro ⟨f,law⟩
  have h₀ : firstPair.1.Holds zero := by
    simp [firstPair,gate,zero,AffineSystem.Holds,AffineEquation.Holds]; decide
  have h₁ : firstPair.2.Holds left := by
    simp [firstPair,gate,left,AffineSystem.Holds,AffineEquation.Holds]; decide
  have h₂ : firstPair.1.Holds right := by
    simp [firstPair,gate,right,AffineSystem.Holds,AffineEquation.Holds]; decide
  have joined := AffineWidthTwo.mix3 ((law zero).mpr (Or.inl h₀))
    ((law left).mpr (Or.inr h₁)) ((law right).mpr (Or.inl h₂))
  have held := (law _).mp joined
  have miss₁ : ¬ firstPair.1.Holds (fun v => zero v + left v + right v) := by
    simp [firstPair,gate,zero,left,right,AffineSystem.Holds,AffineEquation.Holds]; decide
  have miss₂ : ¬ firstPair.2.Holds (fun v => zero v + left v + right v) := by
    simp [firstPair,gate,zero,left,right,AffineSystem.Holds,AffineEquation.Holds]; decide
  exact held.elim miss₁ miss₂

theorem cycles_have_opposite_truth :
    ¬ AffineCoverLeaf.SAT (cycle true) ∧ AffineCoverLeaf.SAT (cycle false) := by
  have checks := guard_cuts_change_with_one_sign
  constructor
  · rintro ⟨a,base,keeps⟩
    have passed : AffineCoverClosure.Holds (cycle true) a := ⟨base,keeps⟩
    have no₀ := impossible_sound checks.1 passed
    have no₁ := impossible_sound checks.2.2.1 passed
    have gates : AffineSystem.Holds [gate false] a ∨ AffineSystem.Holds [gate true] a := by
      simp only [AffineSystem.Holds,List.forall_mem_singleton,gate,AffineEquation.Holds]
      cases (List.map a [0,5]).sum <;> simp
    exact gates.elim no₀ no₁
  · let a : Assignment := fun v => v == 0 || v == 2 || v == 4
    refine ⟨a,by simp [cycle,AffineSystem.Holds],?_⟩
    simp [cycle,bank,gate,a,AffineSystem.Holds,AffineEquation.Holds]

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Controls
