import ResidualTwoClauseBinaryBatch
import ResidualTwoClauseBinaryProjection
import BinaryCoreBarrier

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BoundaryStates (majority)

private def bridge (sign : Bool) (n : Nat) : Query :=
  ([[(n+2,sign),(n+3,false)]],
   [(n,true),(n+1,true),(n+2,true)],[(n,true),(n+1,true),(n+3,true)])

private def edge : Clause Nat := [(0,true),(1,true)]

theorem one_pair_implies_what_each_row_allows_to_fail :
    let p := bridge false 0
    let o := GuardImplicationTable.build p.1
    impliesRow o p.2 edge = true ∧
      impliesRow o (p.2.1,p.2.1) edge = false ∧ impliesRow o (p.2.2,p.2.2) edge = false := by
  decide +kernel

private theorem positive_exact (a : Nat → Bool) :
    CNF.eval a ((bridge false 0).1 ++ [edge]) = (full (bridge false 0)).eval a := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₃ : a 3 <;>
    simp [bridge,edge,full,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂,h₃]

theorem same_support_flips_binary_definability :
    (full (bridge false 0)).map (List.map Prod.fst) = (full (bridge true 0)).map (List.map Prod.fst) ∧
    (∃ b,replace (bridge false 0) = some b) ∧
      ¬ ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 2) ∧ Projects (full (bridge true 0)) g := by
  refine ⟨rfl,?_,?_⟩
  · have size : ∀ r ∈ (bridge false 0).1,r.length ≤ 2 := by simp [bridge]
    have reprSize : ∀ r ∈ (bridge false 0).1 ++ [edge], r.length ≤ 2 := by simp [bridge,edge]
    exact (replace_succeeds_iff size).mpr ⟨_,reprSize,positive_exact⟩
  · rintro ⟨g,fit,view⟩
    let f := full (bridge true 0)
    let a (v : Nat) := v == 0
    let b (v : Nat) := v == 1
    let c (v : Nat) := v == 2 || v == 3
    have hA : f.eval a = true := by decide
    have hB : f.eval b = true := by decide
    have hC : f.eval c = true := by decide
    have joined : f.eval (fun v => majority (a v) (b v) (c v)) = true := (view _).mpr
      (BinaryCoreSummary.projected_majority g f.vars fit a b c ((view _).mp hA) ((view _).mp hB) ((view _).mp hC))
    have fails : f.eval (fun v => majority (a v) (b v) (c v)) = false := by decide
    exact Bool.noConfusion (fails.symm.trans joined)

private def paired : CNF Nat := full (bridge false 0) ++ full (bridge false 4)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 14000000 in
theorem two_separate_pairs_reach_a_binary_decision :
    ClauseMinimum.resolve paired = none ∧
    edge ∈ learned paired ∧ [(4,true),(5,true)] ∈ learned paired ∧ resolve paired = some true := by
  have both : (learned paired).contains edge = true ∧ (learned paired).contains [(4,true),(5,true)] = true := by
    decide +kernel
  exact ⟨by decide +kernel,List.contains_iff_mem.mp both.1,List.contains_iff_mem.mp both.2,by decide +kernel⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences.Controls
