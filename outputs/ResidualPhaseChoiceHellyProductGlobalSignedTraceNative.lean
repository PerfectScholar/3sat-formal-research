import ResidualPhaseChoiceHellyProductGlobalSignedTrace
import ResidualHornPairNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier.DistinctEntry (reduceDistinct)
open SignedPropagationSubstitution (tautology tautology_true)

set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

def clean (f : CNF Nat) : CNF Nat := (f.filter fun r => !tautology r).map List.dedup

private theorem dedup_eval (r : Clause Nat) (u : Nat → Bool) : Clause.eval u r.dedup = r.eval u := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,List.mem_dedup]

theorem clean_eval (f : CNF Nat) (u : Nat → Bool) : (clean f).eval u = f.eval u := by
  apply Bool.eq_iff_iff.mpr
  simp only [clean,CNF.eval_eq_true_iff,List.forall_mem_map,dedup_eval,List.mem_filter]
  constructor
  · intro model r hr
    cases h : tautology r with
    | true => exact tautology_true r u h
    | false => exact model r ⟨hr,by simp only [h,Bool.not_false]⟩
  · intro model r hr
    exact model r hr.1

theorem clean_poly : ComputableInPolyTime clean encCNF encCNF :=
  (map (AutarkyProfile.dedup_poly BatchBinary.encLit)).comp
    (filter (bool_not.comp HornPair.tautology_poly))

def normalized (f : CNF Nat) : CNF Nat := clean (residual f)

theorem normalized_exact (f : CNF Nat) : (normalized f).Satisfiable ↔ f ∈ ThreeSAT :=
  (exists_congr (fun u => by simp only [normalized,clean_eval])).trans (residual_exact f)

theorem normalized_width (f : CNF Nat) : ∀ r ∈ normalized f, r.length ≤ 3 := by
  intro r hr
  obtain ⟨r,fromClean,rfl⟩ := List.mem_map.mp hr
  obtain ⟨fromResidual,plain⟩ := List.mem_filter.mp fromClean
  have seen := (IncidenceAutarky.erase_sublist (signed (reduceDistinct f))).subset fromResidual
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp seen
  exact clean_row_width hw (by simpa only [Bool.not_eq_true'] using plain)

theorem normalized_scope (f : CNF Nat) : (normalized f).vars ⊆ (residual f).vars := by
  intro v present
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp present
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact CNF.mem_vars.mpr ⟨s,(List.mem_filter.mp hs).1,b,List.mem_dedup.mp used⟩

theorem normalized_three (f : CNF Nat) : normalized f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (and_iff_right (normalized_width f)).trans (normalized_exact f)

attribute [local irreducible] clean residual

theorem normalized_poly : ComputableInPolyTime normalized encCNF encCNF := by
  unfold normalized
  exact clean_poly.comp residual_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

