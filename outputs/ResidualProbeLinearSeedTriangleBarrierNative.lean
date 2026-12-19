import ResidualProbeLinearSeedTriangleBarrier
import ResidualProbeLinearSeedScheduleCoverage
import ResidualBinaryTorsoCenterSubsumingCoverage

namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open DistinctSupports (support)

def combined (f : CNF Nat) : CNF Nat := Subsuming.run (strengthen f)

theorem combined_poly : ComputableInPolyTime combined encCNF encCNF :=
  Subsuming.run_poly.comp strengthen_poly

theorem combined_exact (f : CNF Nat) : (combined f).Satisfiable ↔ f.Satisfiable := by
  refine (Subsuming.run_sat (strengthen f)).trans ?_
  simp only [CNF.Satisfiable,strengthens_exact]

theorem combined_fixed {f : CNF Nat} (shape : Padding.Shape f) (distinct : f.Nodup) : combined f = f := by
  rw [combined,strengthens_fixed shape.1 shape.2]
  exact Subsuming.linear_fixed shape.1 distinct

def FixedSAT : Set (CNF Nat) := {f | combined f = f ∧ f ∈ ThreeSAT}

theorem fixed_npHard : NPHard encCNF FixedSAT := by
  obtain ⟨g⟩ := Padding.gadget_exists
  let image (f : CNF Nat) : CNF Nat := (Encoding.reduce g f).dedup
  have cost : ComputableInPolyTime image encCNF encCNF :=
    (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (Encoding.reduce_poly g)
  refine EUThreeSAT_npHard.trans ⟨image,cost,fun f => ?_⟩
  have shape : Padding.Shape (image f) := (Encoding.reduce_shape g f).1.subset (List.dedup_sublist _).subset
  have distinct : (image f).Nodup := List.nodup_dedup _
  have width : ∀ r ∈ image f,r.length ≤ 3 := fun r hr => (shape.1.1 r hr).1.le
  have old : (image f).Satisfiable ↔ (Encoding.reduce g f).Satisfiable := by
    simp only [CNF.Satisfiable,image,WidthThreeProjection.dedup_eval]
  change f ∈ EUThreeSAT ↔ combined (image f) = image f ∧ (∀ r ∈ image f,r.length ≤ 3) ∧ (image f).Satisfiable
  simp only [combined_fixed shape distinct,true_and]
  rw [and_iff_right width]
  exact (old.trans (Encoding.reduce_exact g f)).symm

theorem fixed_npComplete : NPComplete encCNF FixedSAT := by
  refine ⟨?_,fixed_npHard⟩
  let check (f : CNF Nat) := combined f == f
  have test : ComputableInPolyTime check encCNF encBool := beq combined_poly id'
  have lift : PolyTimeReducible encCNF encCNF FixedSAT ThreeSAT := by
    refine ⟨fun f => if check f then f else ([[]] : CNF Nat),test.ite id' (const [[]]),?_⟩
    intro f
    change (combined f = f ∧ f ∈ ThreeSAT) ↔ (if check f then f else [[]]) ∈ ThreeSAT
    by_cases same : combined f = f
    · simp [check,same]
    · simp [check,same,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact lift.mem_NP ThreeSAT_npComplete.1

theorem exists_unsat_fixed : ∃ f : CNF Nat, Padding.Shape f ∧ combined f = f ∧ ¬ f.Satisfiable := by
  obtain ⟨g,linear,noTriangle,dead⟩ := Witness.exists_unsat
  let f : CNF Nat := g.dedup
  have shape : Padding.Shape f := Padding.Shape.subset ⟨linear,noTriangle⟩ (List.dedup_sublist _).subset
  refine ⟨f,shape,combined_fixed shape (List.nodup_dedup _),fun sat => dead ?_⟩
  simpa only [CNF.Satisfiable,f,WidthThreeProjection.dedup_eval] using sat

def checkedStrengthen (f : CNF Nat) : CNF Nat := if Encoding.shapeCheck f then f else strengthen f

theorem checkedStrengthen_eq (f : CNF Nat) : checkedStrengthen f = strengthen f := by
  cases h : Encoding.shapeCheck f with
  | false => simp [checkedStrengthen,h]
  | true =>
    have shape := ((Encoding.shapeCheck_exact f).mp h).1
    simp [checkedStrengthen,h,strengthens_fixed shape.1 shape.2]

theorem checkedStrengthen_poly : ComputableInPolyTime checkedStrengthen encCNF encCNF :=
  Encoding.shapeCheck_poly.ite id' strengthen_poly

theorem staged_has_triangle : ¬ NoTriangle staged := by
  intro quiet
  let a : Clause Nat := [(0,false),(1,false),(3,true)]
  let b : Clause Nat := [(0,false),(2,false),(4,true)]
  let c : Clause Nat := [(1,false),(2,false),(5,true)]
  have bad := quiet a (by decide) b (by decide) c (by decide) (by decide) (by decide) (by decide)
    0 (by decide) 2 (by decide) 1 (by decide)
  exact (by decide : ¬ (0 = (2 : Nat) ∨ 2 = 1 ∨ 1 = 0)) bad

end CanonicalResidual.Probe.SupportClosure.LinearSeeds.TriangleBarrier
