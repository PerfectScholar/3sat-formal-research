import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridDegree
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairRowToGlobalNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FixedDemand

def sparseGlobal (x : CliqueInstance) : Network := splitNetwork (cliqueGlobalUnit x)

def UnitSparseViolation : Set Network := {q | UnitSparseData q ∧ ∃ s : Nat → Bool, violates q s}

theorem sparse_global_valid (x : CliqueInstance) : UnitSparseData (sparseGlobal x) :=
  split_sparse _ (clique_global_unit x)

theorem sparse_global_exact (x : CliqueInstance) :
    x ∈ Clique ↔ ∃ s : Nat → Bool, violates (sparseGlobal x) s :=
  (clique_global_unit_exact x).trans (unit_split_exact _ (clique_global_unit x))

theorem sparse_global_poly : ComputableInPolyTime sparseGlobal encCliqueInstance encNetwork :=
  unit_split_poly.comp clique_global_unit_poly

theorem sparse_unit_violating_hard : NPHard encNetwork UnitSparseViolation :=
  Clique_npHard.trans ⟨sparseGlobal,sparse_global_poly,fun x => by
    change x ∈ Clique ↔ UnitSparseData (sparseGlobal x) ∧ _
    rw [sparse_global_exact]
    exact (and_iff_right (sparse_global_valid x)).symm⟩

theorem P_eq_NP_of_sparse_cut_solver (solve : Network → Bool)
    (cost : ComputableInPolyTime solve encNetwork encBool)
    (exactly : ∀ q, UnitSparseData q → (solve q = true ↔ ∃ s : Nat → Bool, violates q s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Clique_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ sparseGlobal,cost.comp sparse_global_poly,fun x =>
    (sparse_global_exact x).trans (exactly _ (sparse_global_valid x)).symm⟩

#print axioms sparse_global_valid
#print axioms sparse_global_exact
#print axioms sparse_global_poly
#print axioms sparse_unit_violating_hard
#print axioms P_eq_NP_of_sparse_cut_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
