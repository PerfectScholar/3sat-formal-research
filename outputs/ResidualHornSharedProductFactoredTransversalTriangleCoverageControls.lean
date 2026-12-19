import ResidualHornSharedProductFactoredTransversalTriangleCoverage
import ResidualHornSharedProductFactoredTransversalTriangleFixed

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

set_option maxRecDepth 33000
set_option maxHeartbeats 14000000

private def allSigns : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private def pairedCube : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,true),(3,true)],
   [(0,true),(2,false),(3,true)],[(0,false),(1,true),(2,false)],
   [(0,false),(1,false),(2,false)],[(0,true),(1,true),(3,false)],
   [(0,false),(2,true),(3,false)],[(0,true),(1,false),(3,false)]]

private def augmented : CNF Nat := [(50,true),(51,true),(52,true)]::pairedCube

theorem same_mass_recognizes_both_eight_row_cores :
    cover ([],allSigns) = some allSigns ∧ cover ([],pairedCube) = some pairedCube ∧
      solveCNF allSigns = some false ∧ solveCNF pairedCube = some false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem overlapping_extra_row_does_not_hide_certificate :
    AffineClauseVolume.solve ([],augmented) = none ∧
      cover ([],augmented) = some pairedCube ∧ solveCNF augmented = some false :=
  ⟨rfl,rfl,rfl⟩

private def opposedValues : Equations := [⟨[1,2],true⟩]
private def twoUnits : CNF Nat := [[(1,true)],[(2,true)]]

theorem distinct_variable_units_cover_an_affine_base :
    cover ([],twoUnits) = none ∧ cover (opposedValues,twoUnits) = some twoUnits ∧
      refute (opposedValues,twoUnits) = some false :=
  ⟨rfl,rfl,rfl⟩

private def overlapCore : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(0,true),(2,true),(3,true)],
   [(0,false),(1,false),(3,true)],[(1,true),(2,false),(3,true)],
   [(0,true),(1,false),(2,false)],[(1,true),(2,true),(3,false)],
   [(1,false),(2,true),(3,false)],[(1,true),(2,false),(3,false)],
   [(1,false),(2,false),(3,false)]]

theorem overlapping_unsat_core_has_no_disjoint_certificate :
    Triangle.Fixed (encode overlapCore) ∧ ¬ overlapCore.Satisfiable ∧
      ¬ ∃ rows,Certificate [] overlapCore 8 rows := by
  refine ⟨Triangle.encode_fixed (by decide +kernel),?_,?_⟩
  · rintro ⟨a,model⟩
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> cases w : a 3 <;>
      simp [overlapCore,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z,w] at model
  · rintro ⟨rows,cert⟩
    have self : Certificate [] rows 8 rows := ⟨List.Sublist.refl _,cert.small,cert.apart,cert.full⟩
    have essential (r : Clause Nat) (a : Nat → Bool)
        (others : ∀ t ∈ overlapCore,t ≠ r → t.eval a = true) : r ∈ rows := by
      by_contra absent
      refine certificate_unsat self ⟨a,by simp [AffineSystem.Holds],(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro t seen
      exact others t (cert.sublist.subset seen) (fun eq => absent (eq ▸ seen))
    let r₀ : Clause Nat := [(1,true),(2,true),(3,true)]
    let r₁ : Clause Nat := [(0,true),(2,true),(3,true)]
    have h₀ : r₀ ∈ rows := essential r₀ (fun x => x == 0) (by decide +kernel)
    have h₁ : r₁ ∈ rows := essential r₁ (fun x => x == 1) (by decide +kernel)
    obtain ⟨i,hi,eq₀⟩ := List.mem_iff_getElem.mp h₀
    obtain ⟨j,hj,eq₁⟩ := List.mem_iff_getElem.mp h₁
    have apart : i ≠ j := by
      intro eq
      subst j
      exact (show r₀ ≠ r₁ by decide +kernel) (eq₀.symm.trans eq₁)
    rcases lt_or_gt_of_ne apart with lt | lt
    · have sep : AffineClauseVolume.Apart [] r₀ r₁ := by
        simpa only [eq₀,eq₁] using cert.apart.rel_getElem_of_lt hi hj lt
      exact sep (fun _ => false) (by simp [AffineSystem.Holds]) rfl rfl
    · have sep : AffineClauseVolume.Apart [] r₁ r₀ := by
        simpa only [eq₀,eq₁] using cert.apart.rel_getElem_of_lt hj hi lt
      exact sep (fun _ => false) (by simp [AffineSystem.Holds]) rfl rfl

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage
