import ResidualSplitPathSeedBoundaryNecessity

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PairEraseSemantic (emptyCube emptyCube_unsat)

private def positive : CNF Nat := List.replicate 8 [(0,true),(1,true),(2,true)]

theorem same_supplied_region_opposite_boundary :
    positive.map (List.map Prod.fst) = emptyCube.map (List.map Prod.fst) ∧
    given positive = given emptyCube ∧
    SeedRegion (image positive) (given positive) ∧
    SeedRegion (image emptyCube) (given emptyCube) ∧
    CanEnter (image positive) ∧ ForcedOutside (image emptyCube) := by
  have yes : positive ∈ EUThreeSAT := by
    refine ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),fun _ => true,?_⟩
    exact (CNF.eval_eq_true_iff ..).mpr (by
      intro r hr
      have same : r = [(0,true),(1,true),(2,true)] := (List.mem_replicate.mp hr).2
      rw [same]
      rfl)
  exact ⟨by decide +kernel,by decide +kernel,(given_valid _).1,(given_valid _).1,
    (entry_exact positive).mpr yes,(forced_exact emptyCube).mpr fun hit => emptyCube_unsat hit.2⟩

theorem small_alternative_found :
    target ∉ given [] ∧ target ∈ ([0,1,2,3,8] : List Nat) ∧ passes (image []) [0,1,2,3,8] = true := by
  exact ⟨(given_valid []).2.2,by decide,by decide +kernel⟩

def guardedPairs : CNF Nat :=
  [[(2,true),(3,true),(4,true)],[(2,true),(3,false),(4,true)],
   [(2,true),(3,true),(4,false)],[(2,true),(3,false),(4,false)]]

theorem two_variable_conflict_forces_boundary :
    SeedRegion (Hardness.construct guardedPairs) [0,1,2,3,9,10,12] ∧
    ForcedOutside (Hardness.construct guardedPairs) := by
  have width : ∀ r ∈ guardedPairs, r.length ≤ 3 := by
    intro r hr
    simp only [guardedPairs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have guardLive : 2 ∈ guardedPairs.distinctVars := by decide
  let model (v : Nat) := v == 2
  have preset : guardedPairs.eval model = true := by decide
  obtain ⟨root,live,valid,_⟩ := Hardness.construct_certificate width preset
  refine ⟨⟨root,live,valid⟩,fun d hd targetIn => ?_⟩
  have nonempty : d ≠ [] := fun h => List.not_mem_nil (h ▸ hd.1)
  obtain ⟨_,satisfies,read⟩ := Hardness.construct_reads width nonempty hd.2.1 hd.2.2
  let a (v : Nat) := d.contains (Hardness.flags v true)
  have off : a 2 = false := (read 2 guardLive false).mp targetIn
  change guardedPairs.eval a = true at satisfies
  cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [guardedPairs,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,off,h3,h4] at satisfies

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem local_agreement_misses_forced_boundary :
    let ctx := SeedBoundary.setup (Hardness.construct guardedPairs)
    let facts := BranchAgreement.close ctx (0,true)
    facts.contains (BranchAgreement.ban target) = false ∧
      (BranchAgreement.exposed ctx facts).contains target = false := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity.Controls
