import ResidualSemanticBinary
import ResidualCrossingProjectionComplexity

/-! A sound binary relaxation cannot be uniformly exact on the representable inputs
without yielding a polynomial-time decision procedure for 3-SAT. -/
namespace CanonicalResidual.SemanticBinary

open BoundaryStates Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime GuardedCoreProjection

def KnownModelBinaryResidual : Set CrossingProjection.Instance :=
  {f | CrossingProjection.project f ∈ KnownModelMajority}

theorem knownModelBinaryResidual_coNPHard :
    coNPHard CrossingProjection.encInstance KnownModelBinaryResidual := by
  apply ThreeSAT_npHard.compl.trans
  refine ⟨fun f => CrossingProjection.fromCNF (native f),
    CrossingProjection.fromCNF_poly.comp native_poly,fun f => ?_⟩
  change f ∉ ThreeSAT ↔ CrossingProjection.project (CrossingProjection.fromCNF (native f)) ∈ KnownModelMajority
  rw [CrossingProjection.project_fromCNF]
  exact (native_iff f).symm

theorem P_eq_NP_of_binary_relaxation (relax : CNF Nat → CNF Nat)
    (poly : ComputableInPolyTime relax encCNF encCNF)
    (width : ∀ f, ∀ c ∈ relax (native f), c.length ≤ 2)
    (sound : ∀ f a, (native f).eval a = true → Projects (relax (native f)) (native f).vars a)
    (complete : ∀ f, MajorityClosed (fun a => (native f).eval a = true) →
      ∀ a, Projects (relax (native f)) (native f).vars a → (native f).eval a = true)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let query (f : CNF Nat) : CNF Nat := relax (native f) ++ [[(0,true)]]
  have query_poly : ComputableInPolyTime query encCNF encCNF :=
    listAppend' (poly.comp native_poly) (const [[(0,true)]])
  have interpretation (f : CNF Nat) (a : Nat → Bool) :
      (query f).eval a = true ↔ (relax (native f)).eval a = true ∧ a 0 = true := by
    simp [query,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => TwoSAT.solve (query f),TwoSAT.computableInPolyTime_solve.comp query_poly,fun f => ?_⟩
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  constructor
  · intro sat
    obtain ⟨a,model,on⟩ := (native_active_iff f).mpr sat
    obtain ⟨w,lift,agrees⟩ := sound f a model
    refine ⟨?_,⟨w,(interpretation f w).mpr ⟨lift,(agrees 0 (native_guard_live f)).trans on⟩⟩⟩
    intro c added
    rcases List.mem_append.mp added with known | unit
    · exact width f c known
    · obtain rfl := List.mem_singleton.mp unit
      decide
  · rintro ⟨_,w,model⟩
    by_contra no
    have closed := ((native_iff f).mpr no).2.2
    obtain ⟨yes,on⟩ := (interpretation f w).mp model
    have before := complete f closed w ⟨w,yes,fun _ _ => rfl⟩
    exact no ((native_active_iff f).mp ⟨w,before,on⟩)

end CanonicalResidual.SemanticBinary

#print axioms CanonicalResidual.SemanticBinary.knownModelBinaryResidual_coNPHard
#print axioms CanonicalResidual.SemanticBinary.P_eq_NP_of_binary_relaxation
