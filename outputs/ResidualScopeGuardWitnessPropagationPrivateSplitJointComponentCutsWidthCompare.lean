import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsWidthLower
import ResidualSemanticSupportSplitDecodeTseitin
import ResidualSemanticSupportSplitRetagAssembly

/-! Identical canonical inputs separate the bounded-depth solver from parity recovery. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Finset
open SemanticSupport

theorem canonical_odd_expander (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (odd : parityOn univ charge = true) (edgeName : (RotationMap.expander (Fin n)).edges ↪ Nat) :
    let g := RotationMap.expander (Fin n)
    let f := toThreeSAT ((CNF.tseitinFormula g.edgeEnds charge).relabel edgeName)
    RowBound f 3 ∧ ¬ f.Satisfiable ∧
      (∀ k, 2160000 * (3+k) < n → solve k f = none) ∧ SplitDecode.attempt f = some false := by
  let g := RotationMap.expander (Fin n)
  let source := CNF.tseitinFormula g.edgeEnds charge
  let f := toThreeSAT (source.relabel edgeName)
  let E := g.edges ⊕ (Nat × Nat)
  have : Nonempty E := ⟨.inr (0,0)⟩
  let renumber : E ↪ Nat ⊕ (Nat × Nat) :=
    ⟨Sum.map edgeName id,edgeName.injective.sumMap Function.injective_id⟩
  let label : E ↪ Nat := ⟨fun e => splitVarToNat (renumber e),
    splitVarToNat_injective.comp renumber.injective⟩
  let decode := Function.invFun label
  have back : Function.LeftInverse decode label := Function.leftInverse_invFun label.injective
  have same : f = source.to3CNF.relabel label := by
    unfold f toThreeSAT
    rw [SplitRetag.split_relabel]
    simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp]
    rfl
  have definite : SplitDecode.attempt f = some false := by
    simpa [f,source,g,odd] using SplitDecode.attempt_expander n two charge edgeName
  have width : RowBound f 3 := by
    intro r hr
    rw [same] at hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa only [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF hs
  have unsat : ¬ f.Satisfiable := by
    intro model
    have yes := (SplitDecode.attempt_sound definite).mpr ⟨width,model⟩
    simp at yes
  refine ⟨width,unsat,?_,definite⟩
  intro k short
  cases got : solve k f with
  | none => rfl
  | some bit =>
    cases bit with
    | true => exact (unsat ((solve_exact k got).mp rfl)).elim
    | false =>
      have proof := solve_refutation k width got
      rw [same] at proof
      have original := labels_pull_derivation label decode back
        (fun _ hr => (CNF.length_le_three_of_mem_to3CNF hr).trans (Nat.le_add_right 3 k)) proof
      obtain ⟨_,_,_,_,barrier⟩ := expander_matched_width n 2 (by decide) two charge odd
      have bound := barrier (3+k) _ original (fun a => by simp [pullLabels,clauseFact])
      have scale : 1 ≤ 720000 * (3+k) := by omega
      have lower : n ≤ 2160000 * (3+k) := by
        simpa only [max_eq_right scale,Nat.reduceAdd,← Nat.mul_assoc,Nat.reduceMul] using bound
      exact (Nat.not_le_of_lt short lower).elim

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
