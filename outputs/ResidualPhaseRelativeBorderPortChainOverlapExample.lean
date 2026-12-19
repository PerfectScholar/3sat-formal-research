import ResidualPhaseRelativeBorderPortChainOverlapGadget

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private def clause (a b c : Bool) : Clause Nat := [(0,a),(1,b),(2,c)]

private def rest : CNF Nat :=
  [clause true true false,clause true false true,clause true false false,clause false true true,
    clause false true false,clause false false true,clause false false false]

def opposingSource : CNF Nat := clause true true true :: rest

def compatibleSource : CNF Nat := clause true true false :: rest

private theorem opposingSource_unsat : ¬opposingSource.Satisfiable := by
  rintro ⟨a,sat⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [opposingSource,rest,clause,CNF.eval_cons,Clause.eval_cons,h0,h1,h2] at sat

private theorem compatibleSource_sat : compatibleSource.Satisfiable :=
  ⟨fun _ => false,by decide⟩

theorem same_stall_opposite_answers :
    (reduce opposingSource).length=32 ∧ (reduce compatibleSource).length=32 ∧
    (reduce opposingSource).map Constraint.scope=(reduce compatibleSource).map Constraint.scope ∧
    decideTables (reduce opposingSource)=none ∧ decideTables (reduce compatibleSource)=none ∧
    ¬(reduce opposingSource).Satisfiable Table.sem ∧ (reduce compatibleSource).Satisfiable Table.sem := by
  have opposed : opposingSource.IsExactThreeDistinct := by decide
  have compatible : compatibleSource.IsExactThreeDistinct := by decide
  exact ⟨rfl,rfl,by decide,reduce_declines opposed (by decide),reduce_declines compatible (by decide),
    fun sat => opposingSource_unsat ((reduce_exact opposed).mp sat),
    (reduce_exact compatible).mpr compatibleSource_sat⟩

private def fork : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[true,true,false]]⟩,[0,1,2]⟩

private def agrees : Constraint Table Nat := ⟨⟨3,[[false,false,true]]⟩,[1,0,3]⟩

private def disagrees : Constraint Table Nat := ⟨⟨3,[[false,true,true]]⟩,[1,0,3]⟩

private def kept : Constraint Table Nat := ⟨⟨3,[[false,false,false]]⟩,[0,1,2]⟩

private def emptyOn (scope : List Nat) : Constraint Table Nat := ⟨⟨3,[]⟩,scope⟩

theorem partial_overlap_refines :
    ScopeConjunction.refineTables [fork,agrees]=[fork,agrees] ∧
    ScopeConjunction.refineTables [fork,disagrees]=[fork,disagrees] ∧
    refine [fork,agrees]=[kept,agrees] ∧
    refine [fork,disagrees]=[emptyOn [0,1,2],emptyOn [1,0,3]] := by decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap
