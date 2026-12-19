import ResidualPhaseRelativeBorderPortChainParityLiftNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP.EdgeSolver (checkConstraint checkModel decideSAT)

private def disj (x y z : Bool) : Bool := x || y || z

private def agree (x y z : Bool) : Bool := (x==y) && (y==z)

def clauseRegion : List NeutralCycle.Gate := bundle [(0,true),(1,true),(2,true)]

def equalityRegion : List NeutralCycle.Gate :=
  merge ((CNF.implicationCycle ([0,1,2] : List Nat)).map bundle)

private theorem clause_scope : scope clauseRegion=[0,1,2] := by decide

private theorem equality_scope : scope equalityRegion=[0,1,2] := by decide

private theorem clause_sem (a : Nat → Bool) : region a clauseRegion ↔ disj (a 0) (a 1) (a 2)=true := by
  rw [clauseRegion,bundle_exact]
  simp [disj,Clause.eval,Literal.eval,or_assoc]

private theorem equality_sem (a : Nat → Bool) :
    region a equalityRegion ↔ agree (a 0) (a 1) (a 2)=true := by
  rw [equalityRegion,merge_exact]
  simp only [List.forall_mem_map,bundle_exact,← CNF.eval_eq_true_iff]
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [CNF.implicationCycle,CNF.implicationPath,CNF.eval,Clause.eval,Literal.eval,agree,x,y,z]

private def tripleTable (test : Bool → Bool → Bool → Bool) : Constraint Table Nat :=
  ⟨⟨3,(bitWords 3).filter fun w => test (w.getD 0 false) (w.getD 1 false) (w.getD 2 false)⟩,[0,1,2]⟩

private theorem tripleTable_exact {gs : List NeutralCycle.Gate} (names : scope gs=[0,1,2])
    (test : Bool → Bool → Bool → Bool)
    (correct : ∀ a : Nat → Bool, region a gs ↔ test (a 0) (a 1) (a 2)=true) :
    table gs=tripleTable test := by
  have rows : (bitWords 3).filter (testRow gs) =
      (bitWords 3).filter (fun w => test (w.getD 0 false) (w.getD 1 false) (w.getD 2 false)) := by
    apply List.filter_congr
    intro w used
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp ((mem_bitWords 3 w).mp used)
    apply Bool.eq_iff_iff.mpr
    rw [testRow,cofactor_exact,correct]
    simp [withBits,SAT.assignment,nameFormula_vars,names]
  unfold table tripleTable
  rw [names]
  change (⟨⟨3,(bitWords 3).filter (testRow gs)⟩,[0,1,2]⟩ : Constraint Table Nat)=_
  rw [rows]

private theorem clause_table : table clauseRegion=tripleTable disj :=
  tripleTable_exact clause_scope _ clause_sem

private theorem equality_table : table equalityRegion=tripleTable agree :=
  tripleTable_exact equality_scope _ equality_sem

set_option maxRecDepth 4000
set_option maxHeartbeats 850000

theorem equality_table_rows :
    table equalityRegion=⟨⟨3,[[false,false,false],[true,true,true]]⟩,[0,1,2]⟩ := by
  rw [equality_table]
  decide

theorem parityLift_clause_checked : checkConstraint (constraint (table clauseRegion,0))=true := by
  rw [clause_table]
  decide

theorem parityLift_equality_declines : checkConstraint (constraint (table equalityRegion,0))=false := by
  rw [equality_table]
  decide

theorem base_clause_declines : Edge.solve [clauseRegion]=none := by
  have thin : narrow [clauseRegion]=true := by simp [narrow,clause_scope]
  have src : tables [clauseRegion]=[tripleTable disj] := by simp [tables,clause_table]
  rw [Edge.solve,ite_eq_left thin,src]
  decide

theorem lifted_clause_accepts : liftedSolve [clauseRegion]=some true := by
  have thin : narrow [clauseRegion]=true := by simp [narrow,clause_scope]
  have src : tables [clauseRegion]=[tripleTable disj] := by simp [tables,clause_table]
  let f := lift [tripleTable disj]
  have notEmpty : hasEmpty f=false := by decide
  have checked : checkModel (double f)=true := by decide
  have result : liftedSolve [clauseRegion]=some (decideSAT (double f)) := by
    rw [liftedSolve,ite_eq_left thin,src]
    change solveTables f=_
    simp [solveTables,notEmpty,checked]
  have feasible : Feasible [clauseRegion] := by
    refine ⟨fun _ => true,?_⟩
    intro gs present
    obtain rfl := List.mem_singleton.mp present
    exact (clause_sem _).mpr rfl
  rw [result,(liftedSolve_sound result).mpr feasible]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift
