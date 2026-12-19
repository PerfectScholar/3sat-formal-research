import ResidualBinaryTorsoArticulationSweepNative

/-! Submit the fixed point to the exact residual entries while keeping all
definite results on the original residual. -/
namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases

set_option maxHeartbeats 1650000

def direct (f : CNF Nat) : Option Bool :=
  (Cycle.MixedCover.solve f).orElse (fun _ => Articulation.attempt f)

def solve (f : CNF Nat) : Option Bool :=
  (direct f).orElse (fun _ => direct (run f))

def DirectCover (f : CNF Nat) : Prop :=
  Cycle.MixedCover.Coverage f ∨ Articulation.HasPort f

def Coverage (f : CNF Nat) : Prop := DirectCover f ∨ DirectCover (run f)

theorem direct_exact {f : CNF Nat} {b : Bool} (h : direct f = some b) :
    b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ => Cycle.MixedCover.solve_exact) (fun _ => Articulation.attempt_exact) h

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ => direct_exact)
    (fun _ hs => (direct_exact hs).trans (run_sat f)) h

theorem solve_retains_direct {f : CNF Nat} {b : Bool} (h : direct f = some b) :
    solve f = some b := by simp only [solve,h,Option.orElse_some]

theorem solve_retains {f : CNF Nat} {b : Bool} (h : Cycle.MixedCover.solve f = some b) :
    solve f = some b := solve_retains_direct (by simp only [direct,h,Option.orElse_some])

theorem solve_retains_articulation {f : CNF Nat} {b : Bool} (h : Articulation.attempt f = some b) :
    solve f = some b := by
  apply solve_retains_direct
  cases old : Cycle.MixedCover.solve f with
  | none => simpa only [direct,old,Option.orElse_none] using h
  | some c =>
    have same := Bool.eq_iff_iff.mpr ((Cycle.MixedCover.solve_exact old).trans
      (Articulation.attempt_exact h).symm)
    simp only [direct,old,Option.orElse_some,same]

theorem solve_of_reduced {f : CNF Nat} {b : Bool} (h : direct (run f) = some b) :
    solve f = some b := by
  cases old : direct f with
  | none => simpa only [solve,old,Option.orElse_none] using h
  | some c =>
    have same := Bool.eq_iff_iff.mpr ((direct_exact old).trans
      ((direct_exact h).trans (run_sat f)).symm)
    simp only [solve,old,Option.orElse_some,same]

theorem direct_total {f : CNF Nat} (width : WidthThree f) (covers : DirectCover f) :
    ∃ b,direct f = some b := by
  rcases covers with cover | cover
  · obtain ⟨b,h⟩ := Cycle.MixedCover.solve_total width cover
    exact ⟨b,by simp only [direct,h,Option.orElse_some]⟩
  · exact Mixed.orElse_later (Articulation.attempt_total width cover)

theorem solve_total {f : CNF Nat} (width : WidthThree f) (covers : Coverage f) :
    ∃ b,solve f = some b := by
  rcases covers with first | after
  · obtain ⟨r,h⟩ := direct_total width first
    exact ⟨r,solve_retains_direct h⟩
  · exact Mixed.orElse_later (direct_total (run_width width) after)

theorem direct_poly : ComputableInPolyTime direct encCNF (encOption encBool) :=
  Mixed.orElse_poly Cycle.MixedCover.solve_poly Articulation.attempt_poly

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  Mixed.orElse_poly direct_poly (direct_poly.comp run_poly)

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open CanonicalResidual.BinaryTorsoPath.Articulation.Contraction

def withArticulationSweep (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => Sweep.solve (directHardResidual g f))

theorem articulation_sweep_exact {g : Gadget} {f : CNF Nat} {b : Bool}
    (h : withArticulationSweep g f = some b) : b = true ↔ f ∈ EUThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => hard_covering_result_exact)
    (fun _ hit => (Sweep.solve_exact hit).trans (hard_table_exact g f)) h

theorem articulation_sweep_retains {g : Gadget} {f : CNF Nat} {b : Bool}
    (old : withCycleSearch g f = some b) : withArticulationSweep g f = some b := by
  cases h : hardCoveringResult g f with
  | some c => simpa only [withArticulationSweep,withCycleSearch,h,Option.orElse_some] using old
  | none =>
    have solved := Sweep.solve_retains (by simpa only [withCycleSearch,h,Option.orElse_none] using old)
    simpa only [withArticulationSweep,h,Option.orElse_none] using solved

attribute [local irreducible] hardCoveringResult directHardResidual Sweep.solve ComputableInPolyTime encList encPair in
theorem articulation_sweep_poly (g : Gadget) :
    ComputableInPolyTime (withArticulationSweep g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp Sweep.solve_poly (hard_table_poly g))

theorem P_eq_NP_of_covered_articulation_sweep (g : Gadget)
    (cover : ∀ f, hardCoveringResult g f = none → Sweep.Coverage (directHardResidual g f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) : Bool := (Sweep.solve r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput Sweep.solve_poly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f hold
  obtain ⟨b,answer⟩ := Sweep.solve_total (actual_direct_width g f) (cover f hold)
  simpa only [ask,answer,Option.getD_some] using Sweep.solve_exact answer

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
