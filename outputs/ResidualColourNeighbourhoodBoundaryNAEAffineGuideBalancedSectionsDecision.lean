import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 22500
set_option maxHeartbeats 9500000
attribute [local irreducible] ComputableInPolyTime

def preprocess (k : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (run k (Propagation.close (Propagation.init f))).getD false

theorem preprocess_sound {k : Nat} {f : Formula} (yes : preprocess k f = true) : f.NAESatisfiable := by
  let s := Propagation.close (Propagation.init f)
  obtain ⟨short,arg⟩ := Bool.and_eq_true_iff.mp yes
  have sub : s.2 ⊆ f := (Propagation.close_raw_sublist (Propagation.init f)).subset
  have charted : RankSearch.Charted s := by
    intro e used
    obtain ⟨r,owned,rfl⟩ := List.mem_map.mp used
    exact Propagation.close_extends (Propagation.init f) (List.mem_map_of_mem (sub owned))
  have width : ∀ r ∈ s.2,r.length ≤ 3 := fun r used =>
    (FiveBoundary.widthCheck_exact f).mp short r (sub used)
  have found : run k s = some true := by
    change (run k s).getD false = true at arg
    cases answer : run k s with
    | none => simp [answer] at arg
    | some b => simpa [answer] using arg
  obtain ⟨a,model⟩ := (run_exact ⟨charted,width⟩ found).mp rfl
  exact ⟨a,((Propagation.close_exact (Propagation.init f) a).mp model).2⟩

theorem preprocess_poly (k : Nat) : ComputableInPolyTime (preprocess k) C B :=
  bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput
    ((run_poly k).comp (Propagation.close_poly.comp (chart_poly.prod id'))) (const false))

def solve (k d : Nat) (f : Formula) : Option Bool :=
  if preprocess k f then some true else ConditionedComponents.solve k d f

theorem solve_exact {k d : Nat} {f : Formula} {b : Bool} (found : solve k d f = some b) :
    b = true ↔ f.NAESatisfiable := by
  by_cases yes : preprocess k f = true
  · have answer : true = b := by simpa [solve,yes] using found
    exact iff_of_true answer.symm (preprocess_sound yes)
  · exact ConditionedComponents.solve_exact (by simpa [solve,yes] using found)

theorem solves_prior {k d : Nat} {f : Formula} {b : Bool} (prior : ConditionedComponents.solve k d f = some b) :
    solve k d f = some b := by
  by_cases yes : preprocess k f = true
  · have answer := (ConditionedComponents.solve_exact prior).mpr (preprocess_sound yes)
    simp [solve,yes,answer]
  · simpa [solve,yes] using prior

theorem solve_poly (k d : Nat) : ComputableInPolyTime (solve k d) C O :=
  (preprocess_poly k).ite (const (some true)) (ConditionedComponents.solve_poly k d)

def decision (k d : Nat) (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve k d f).getD false

theorem P_eq_NP_of_total_ternary {k d : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve k d f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision k d) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly k d) (const false))
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision k d,time,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision k d f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have width := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,width,found] using (solve_exact found).symm
  · have invalid : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,invalid]

#print axioms preprocess_sound
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
