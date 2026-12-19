import MixedAffineProjection
import PolarityRejectionParityCNF

/-! Exact cost of writing a parity projection as CNF on the visible variables. -/
namespace ProjectedParityCNFLower

open Cslib.Logic.PL PolarityProjection
open PropagationRepair (falsify falsify_sound opposite)
open AffinePivotDefect (F₂)

variable {V : Type} [DecidableEq V]

theorem cube_eq_falsity (c : Clause V) (a : V → Bool) :
    Matches (falsify c) a ↔ Clause.eval a c = false := by
  constructor
  · intro known
    cases result : Clause.eval a c
    · rfl
    · obtain ⟨l, member, value⟩ := List.any_eq_true.mp result
      have sign : a l.1 = l.2 := by simpa only [Literal.eval_eq_true_iff] using value
      have inCube : opposite l ∈ falsify c :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, member, rfl⟩)
      have neg := known (opposite l) inCube
      have impossible : l.2 = !l.2 := sign.symm.trans neg
      cases h : l.2 <;> simp [h] at impossible
  · exact falsify_sound c a

theorem parity_clause_lower (n : Nat) (f : CNF (Fin (n + 1)))
    (represents : ∀ a, f.eval a = true ↔ paritySum a = 0) : 2 ^ n ≤ f.length := by
  let catalog := fun i : Fin f.length => falsify (f.get i)
  have sound (i : Fin f.length) : OddCube (catalog i) := by
    intro a known
    apply (parity_affine_cover_exact n a).mp
    intro even
    have model := (represents a).mpr even
    have clauseTrue := (CNF.eval_eq_true_iff _ _).mp model (f.get i) (List.get_mem f i)
    have clauseFalse := (cube_eq_falsity _ a).mp known
    rw [clauseFalse] at clauseTrue
    contradiction
  have cover (a : Fin (n + 1) → Bool) (odd : paritySum a = 1) : ∃ i, Matches (catalog i) a := by
    classical
    by_contra missing
    have sat : f.eval a = true := (CNF.eval_eq_true_iff _ _).mpr (by
      intro c member
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
      cases result : Clause.eval a (f.get i)
      · exact (missing ⟨i, (cube_eq_falsity _ a).mpr result⟩).elim
      · rfl)
    exact ((parity_affine_cover_exact n a).mpr odd) ((represents a).mp sat)
  simpa using odd_catalog_lower n catalog sound cover

def blockAssignment {d : Nat} (x : Fin d → Bool) : Clause (Fin d) :=
  (List.finRange d).map fun i => (i, !x i)

private theorem blocking_exact {d : Nat} (x a : Fin d → Bool) :
    Clause.eval a (blockAssignment x) = false ↔ a = x := by
  rw [← cube_eq_falsity]
  constructor
  · intro known
    funext i
    have inClause : (i, !x i) ∈ blockAssignment x :=
      List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
    have inCube : opposite (i, !x i) ∈ falsify (blockAssignment x) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, inClause, rfl⟩)
    simpa [PropagationRepair.opposite] using known _ inCube
  · rintro rfl l hit
    obtain ⟨p, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
    simp [PropagationRepair.opposite]

noncomputable def directParity (n : Nat) : CNF (Fin (n + 1)) :=
  (Finset.univ : Finset (Fin n → Bool)).toList.map
    (fun coord => blockAssignment (((odd_equiv n).symm coord).val))

theorem directParity_size (n : Nat) : (directParity n).length = 2 ^ n := by
  classical
  simp [directParity]

theorem directParity_exact (n : Nat) (a : Fin (n + 1) → Bool) :
    (directParity n).eval a = true ↔ paritySum a = 0 := by
  constructor
  · intro model
    by_contra uneven
    let x : oddAssignments n := ⟨a, (parity_affine_cover_exact n a).mp uneven⟩
    let coord := odd_equiv n x
    have that : ((odd_equiv n).symm coord).val = a :=
      congrArg Subtype.val ((odd_equiv n).symm_apply_apply x)
    have belongs : blockAssignment a ∈ directParity n :=
      List.mem_map.mpr ⟨coord, Finset.mem_toList.mpr (Finset.mem_univ _), congrArg blockAssignment that⟩
    have clauseTrue := (CNF.eval_eq_true_iff _ _).mp model _ belongs
    rw [(blocking_exact a a).mpr rfl] at clauseTrue
    contradiction
  · intro even
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c belongs
    obtain ⟨coord, _, rfl⟩ := List.mem_map.mp belongs
    let odd := (odd_equiv n).symm coord
    cases result : Clause.eval a (blockAssignment odd.val)
    · have same := (blocking_exact odd.val a).mp result
      rw [same, odd.property] at even
      exact ((by decide : (1 : F₂) ≠ 0) even).elim
    · rfl

theorem chain_projection_size (n : Nat) (f : CNF (Fin (n + 1)))
    (represents : ∀ a, f.eval a = true ↔ HasParityExtension a) : 2 ^ n ≤ f.length :=
  parity_clause_lower n f (fun a => (represents a).trans (parity3CNF_projection a))

end ProjectedParityCNFLower

#print axioms ProjectedParityCNFLower.parity_clause_lower
#print axioms ProjectedParityCNFLower.directParity_size
#print axioms ProjectedParityCNFLower.directParity_exact
#print axioms ProjectedParityCNFLower.chain_projection_size
