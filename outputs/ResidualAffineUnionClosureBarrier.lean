import ResidualAffineUnionClosureNative
import ResidualSharedXORTwoSATBarrier

/-! A full two-coordinate projection leaves no affine consequence of a binary disjunction. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cofactor (Assignment)
open AffineRows (Equations)
open Binary (clauseFactor)

def FullPair (F : Equations) (l r : Literal Nat) : Prop :=
  ∀ x y : Bool, ∃ a : Assignment, F.Holds a ∧ a l.1 = x ∧ a r.1 = y

private theorem factor_bits (l r : Literal Nat) (a : Assignment) :
    PrivateXORProjection.factor (clauseFactor [l,r]) a = true ↔ a l.1 = l.2 ∨ a r.1 = r.2 := by
  simp [clauseFactor,PrivateXORProjection.factor,Literal.eval_eq_true_iff]

theorem fullPair_no_affine_information {F G : Equations} {l r : Literal Nat} (square : FullPair F l r)
    (entails : ∀ a : Assignment, F.Holds a → PrivateXORProjection.factor (clauseFactor [l,r]) a = true → G.Holds a)
    (a : Assignment) (board : F.Holds a) : G.Holds a := by
  by_cases good : PrivateXORProjection.factor (clauseFactor [l,r]) a = true
  · exact entails a board good
  have miss (x y : Bool) (no : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all
  have noL := miss _ _ (fun h => good ((factor_bits l r a).mpr (Or.inl h)))
  have noR := miss _ _ (fun h => good ((factor_bits l r a).mpr (Or.inr h)))
  obtain ⟨b,hb,bL,bR⟩ := square l.2 (!r.2)
  obtain ⟨c,hc,cL,cR⟩ := square (!l.2) r.2
  let d : Assignment := fun v => a v + b v + c v
  have dL : d l.1 = l.2 := by
    change a l.1 + b l.1 + c l.1 = l.2
    rw [noL,bL,cL]
    cases l.2 <;> decide
  have dF := AffineWidthTwo.mix3 board hb hc
  have bG := entails b hb ((factor_bits l r b).mpr (Or.inl bL))
  have cG := entails c hc ((factor_bits l r c).mpr (Or.inr cR))
  have dG := entails d dF ((factor_bits l r d).mpr (Or.inl dL))
  have recovered : (fun v => b v + c v + d v) = a := by
    funext v
    change b v + c v + (a v + b v + c v) = a v
    cases a v <;> cases b v <;> cases c v <;> decide
  exact recovered ▸ AffineWidthTwo.mix3 bG cG dG

theorem fullPair_refuses {F : Equations} {l r : Literal Nat} (square : FullPair F l r) :
    convert (F,clauseFactor [l,r]) = none := by
  cases h : convert (F,clauseFactor [l,r]) with
  | none => rfl
  | some G =>
    obtain ⟨a,board,hL,hR⟩ := square (!l.2) (!r.2)
    have all := fullPair_no_affine_information square (fun _ hb => (convert_exact h hb).mpr) a board
    have opposite (b : Bool) : (!b) ≠ b := by cases b <;> decide
    rcases (factor_bits l r a).mp ((convert_exact h board).mp all) with yes | yes
    · rw [hL] at yes
      exact (opposite _ yes).elim
    · rw [hR] at yes
      exact (opposite _ yes).elim

private theorem encode_factors_fixed (f : CNF Nat) : step (Binary.factorsOnly (AffinePropagationBarrier.encode f)) =
    Binary.factorsOnly (AffinePropagationBarrier.encode f) := by
  apply (fixed_no_conversion _).mpr
  intro g hg
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
  obtain ⟨p,_,inLink⟩ := List.mem_flatMap.mp hc
  have reject (k : Nat) (small : k ≤ 2) : convert ((AffinePropagationBarrier.encode f).1,
      clauseFactor (AffinePropagationBarrier.link p k)) = none :=
    fullPair_refuses (AffinePropagationBarrier.selector_original_square f p.2 k _ small)
  simp only [AffinePropagationBarrier.links,List.mem_cons,List.not_mem_nil,or_false] at inLink
  rcases inLink with rfl | rfl | rfl
  · exact reject 0 (by decide)
  · exact reject 1 (by decide)
  · exact reject 2 (by decide)

theorem reduction_fixed (f : CNF Nat) : step (Binary.reduction f) = Binary.reduction f := by
  unfold Binary.reduction AffinePropagationBarrier.prepare
  split
  · exact encode_factors_fixed f
  · have h : pick (Binary.factorsOnly AffinePropagationBarrier.bad) = none := by decide +kernel
    simp [step,h]

def FixedChoiceSAT : Set State := {s | step s = s ∧ Binary.TwoChoices s ∧ Satisfiable s}

theorem fixedChoice_hard : NPHard encState FixedChoiceSAT := ThreeSAT_npComplete.2.trans
  ⟨Binary.reduction,Binary.reduction_poly,fun f => ⟨fun sat =>
    ⟨reduction_fixed f,Binary.reduction_two f,(Binary.reduction_exact f).mpr sat⟩,
    fun accepted => (Binary.reduction_exact f).mp accepted.2.2⟩⟩

theorem P_eq_NP_of_fixed_choice_solver (ask : State → Bool) (fast : ComputableInPolyTime ask encState encBool)
    (correct : ∀ s, step s = s → Binary.TwoChoices s → (ask s = true ↔ Satisfiable s))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ Binary.reduction)
    (fast.comp Binary.reduction_poly)
    (fun f => (correct _ (reduction_fixed f) (Binary.reduction_two f)).trans (Binary.reduction_exact f)) enc

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.fullPair_no_affine_information
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.fixedChoice_hard
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.P_eq_NP_of_fixed_choice_solver
