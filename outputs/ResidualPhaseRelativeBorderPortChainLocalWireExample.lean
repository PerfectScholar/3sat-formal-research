import ResidualPhaseRelativeBorderPortChainLocalWireSupport
import ResidualPhaseRelativeBorderPortChainOverlapExample

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP

theorem encode_length (k : Nat) (f : CNF Nat) : (encode k f).length=f.length+3*f.length*(2*(k+1)) := by
  have two (edges : List Nat) (p : Nat) :
      (edges.flatMap (fun e => [Site.gate p e false,Site.gate p e true])).length=2*edges.length := by
    induction edges with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons,ih,Nat.mul_succ]
  have total (ports : List Nat) :
      (ports.flatMap (fun p => (List.range (k+1)).flatMap (fun e =>
        [Site.gate p e false,Site.gate p e true]))).length=ports.length*(2*(k+1)) := by
    induction ports with
    | nil => simp
    | cons p ports ih => simp [List.flatMap_cons,two,ih,Nat.succ_mul,Nat.add_comm]
  rw [encode,List.length_map,sites,List.length_append,List.length_map,total]
  simp

theorem same_budget_opposite_answers (k : Nat) :
    let opposing := encode k Overlap.opposingSource
    let compatible := encode k Overlap.compatibleSource
    opposing.length=compatible.length ∧ JointSupport k opposing ∧ JointSupport k compatible ∧
      ¬opposing.Satisfiable Table.sem ∧ compatible.Satisfiable Table.sem := by
  have ou : Overlap.opposingSource.IsExactThreeDistinct := by decide
  have cy : Overlap.compatibleSource.IsExactThreeDistinct := by decide
  have outcomes := Overlap.same_stall_opposite_answers.2.2.2.2.2
  have no : ¬Overlap.opposingSource.Satisfiable := fun sat =>
    outcomes.1 ((Overlap.reduce_exact ou).mpr sat)
  have yes : Overlap.compatibleSource.Satisfiable := (Overlap.reduce_exact cy).mp outcomes.2
  refine ⟨?_,encode_jointSupport k _,encode_jointSupport k _,?_,(encode_exact cy k).mpr yes⟩
  · rw [encode_length,encode_length]
    rfl
  · exact fun sat => no ((encode_exact ou k).mp sat)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
