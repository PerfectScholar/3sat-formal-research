import ResidualScopeMomentConditioning
import ResidualScopeQuadraticTableHull

/-! Two tables with the same quadratic hull can have different pinned hulls. -/
namespace CanonicalResidual.NAE.QuadraticMoments.ConditioningExamples

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeAffineSamples (AffineReads affineReads_congr hull_mono odd_sum_affine row_affine)
open TableHull (expand reads_expand)

def whole : Table := ([0,1,2],SameScopeTrim.words)

def cut : Table := ([0,1,2],SameScopeTrim.words.take 7)

def pin (t : Table) : Table := (t.1,t.2.filter (fun w => value t.1 w 0))

private def witnesses : List Point := (expand cut).2.map (value (expand cut).1)

private theorem missing_in_hull :
    AffineReads (expand cut) (interpret (fun _ => true)) := by
  have inside : ∀ p ∈ witnesses, AffineReads (expand cut) p := by
    intro p hp
    obtain ⟨w,in_,rfl⟩ := List.mem_map.mp hp
    exact row_affine in_
  have all := odd_sum_affine (expand cut) witnesses inside (by decide +kernel)
  exact (affineReads_congr (t := expand cut) (by decide +kernel)).mp all

theorem initial_hulls_equal (a : Point) : AffineReads (expand whole) a ↔ AffineReads (expand cut) a := by
  constructor
  · apply hull_mono (t := expand whole) (u := expand cut) rfl
    have cases_ : ∀ w ∈ (expand whole).2, w ∈ (expand cut).2 ∨ w = [true,true,true,true,true,true] := by
      decide +kernel
    intro w used
    rcases cases_ w used with old | rfl
    · exact row_affine old
    · exact (affineReads_congr (t := expand cut) (by decide +kernel)).mp missing_in_hull
  · apply hull_mono (t := expand cut) (u := expand whole) rfl
    have sub : (expand cut).2 ⊆ (expand whole).2 := by decide +kernel
    exact fun _ used => row_affine (sub used)

theorem pinned_hulls_differ :
    AffineReads (expand (pin whole)) (interpret (fun _ => true)) ∧
      ¬ AffineReads (expand (pin cut)) (interpret (fun _ => true)) := by
  constructor
  · have all : ScopeConsistency.Reads (pin whole) (fun _ => true) := by
      unfold ScopeConsistency.Reads
      decide +kernel
    exact ScopeAffineSamples.reads_affine ((reads_expand ..).mpr all)
  · intro hull
    let law : AffineEquation Nat := ⟨[pair 1 2],false⟩
    have violation := ScopeAffineSamples.equation_transfer hull law (by decide +kernel) (by decide +kernel)
    change interpret (fun _ => true) (pair 1 2) + 0 = false at violation
    simp [interpret_pair] at violation

end CanonicalResidual.NAE.QuadraticMoments.ConditioningExamples
