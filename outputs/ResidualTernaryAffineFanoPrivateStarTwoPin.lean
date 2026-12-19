import ResidualTernaryAffineFanoPrivateStarExact

/-! Two pins can leave an affine gap even when every private assignment is used. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

private structure Pairing where
  omitted : Names
  other : Names
  pin : Nat
  shared : Nat
  zero : Nat
  one : Nat

private def pairings : List Pairing :=
  [⟨[1,4,5],[2,4,6],2,4,5,6⟩,
   ⟨[1,6,7],[2,5,7],2,7,6,5⟩,
   ⟨[2,4,6],[1,4,5],1,4,6,5⟩,
   ⟨[2,5,7],[1,6,7],1,7,5,6⟩]

private def exclusions : Form := pairings.map fun q => signed q.omitted true

def twoPinBlock : Form := fano.filter fun r => !exclusions.contains r

def twoPinEquation : Eqn := ⟨[5,6],true⟩

private theorem pairing_data : ∀ q ∈ pairings,
    q.other ∈ fanoTriples ∧ signed q.other true ≠ signed q.omitted true ∧
    q.pin ∈ ([1,2] : Names) ∧ q.shared ∈ q.omitted ∧ q.zero ∈ q.omitted ∧
    ((q.zero = 5 ∧ q.one = 6) ∨ (q.zero = 6 ∧ q.one = 5)) ∧
    ∀ v ∈ q.other, v = q.pin ∨ v = q.shared ∨ v = q.one := by decide +kernel

theorem two_pin_private_invariant {a : Assignment} (first : a 1 = false) (second : a 2 = false)
    {c : Clause Nat} (source : c ∈ fano) (missing : c ∉ twoPinBlock)
    (privateModel : PrivateModel fano c a) : twoPinEquation.Holds a := by
  have excluded : c ∈ exclusions := by
    by_contra absent
    exact missing (List.mem_filter.mpr ⟨source,by simp [absent]⟩)
  obtain ⟨q,listed,rfl⟩ := List.mem_map.mp excluded
  obtain ⟨line,different,pinListed,sharedListed,zeroListed,order,shape⟩ := pairing_data q listed
  have pinZero : a q.pin = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pinListed
    rcases pinListed with h | h
    · simpa [h] using first
    · simpa [h] using second
  have sharedZero : a q.shared = false := false_row_color (d := (q.omitted,true)) privateModel.1 sharedListed
  have zero : a q.zero = false := false_row_color (d := (q.omitted,true)) privateModel.1 zeroListed
  have companion : signed q.other true ∈ fano := by
    rw [← entries_rows]
    exact List.mem_map_of_mem (f := clause) ((entry_mem (d := (q.other,true))).mpr line)
  have hit := privateModel.2 _ companion different
  obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp hit
  obtain ⟨v,on,rfl⟩ := List.mem_map.mp used
  have one : a q.one = true := by
    rcases shape v on with rfl | rfl | rfl
    · rw [pinZero] at value
      contradiction
    · rw [sharedZero] at value
      contradiction
    · exact value
  rcases order with ⟨five,six⟩ | ⟨six,five⟩
  · rw [five] at zero
    rw [six] at one
    simp [twoPinEquation,AffineEquation.Holds,zero,one,Bool.zero_eq_false,Bool.add_eq_xor]
  · rw [six] at zero
    rw [five] at one
    simp [twoPinEquation,AffineEquation.Holds,zero,one,Bool.zero_eq_false,Bool.add_eq_xor]

theorem two_pin_private_exists : ∃ c ∈ fano, c ∉ twoPinBlock ∧
    ∃ a : Assignment, a 1 = false ∧ a 2 = false ∧ PrivateModel fano c a := by
  refine ⟨signed [1,4,5] true,by decide +kernel,by decide +kernel,
    phase [1,4,5] false (some 2),by decide +kernel,by decide +kernel,?_⟩
  exact phase_private (by decide +kernel) true (some 2)

def escapingPoint : Assignment := fun v => v == 3

theorem two_pin_gap :
    escapingPoint 1 = false ∧ escapingPoint 2 = false ∧
    twoPinBlock.eval escapingPoint = true ∧ ¬ twoPinEquation.Holds escapingPoint := by decide +kernel

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
