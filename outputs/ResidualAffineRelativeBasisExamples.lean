import ResidualAffineRelativeBasisSolver
import ResidualBinaryFrameParityExamples

namespace CanonicalResidual.AffineRelativeBasis.Examples

open Cslib.Logic.PL Cslib.Complexity
open BinaryFrameMonomials (product solveCap)
open PhaseJoin.AffineRows (Eqn)

private def repeated : Eqn := ⟨[0,1],true⟩

theorem repeated_collapses (n : Nat) :
    select [] (List.replicate (n+1) repeated) = [repeated] := by
  have first : step [] [] repeated = [repeated] := by decide +kernel
  have stays : step [] [repeated] repeated = [repeated] := by decide +kernel
  have loop (m : Nat) : (List.replicate m repeated).foldl (step []) [repeated] = [repeated] := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.foldl_cons,stays,ih]
  rw [select,List.replicate_succ,List.foldl_cons,first,loop]

theorem repeated_product_size (n : Nat) :
    let chosen := select [] (List.replicate (n+1) repeated)
    (product chosen.length [] chosen).length = 2 ∧
      (product (n+1) [] (List.replicate (n+1) repeated)).length = 2^(n+1) := by
  dsimp only
  rw [repeated_collapses]
  exact ⟨rfl,BinaryFrameMonomials.Examples.repeated_equation_expands (n+1)⟩

theorem repeated_budget_dispatch (n : Nat) (f : CNF Nat) :
    solveBudget (n+1) (select [] (List.replicate (n+1) repeated),f) =
      solveCap 1 ([repeated],f) := by
  rw [repeated_collapses]
  exact solveBudget_uses_count (by simp)

private def equations : XORSAT.System :=
  [⟨[0,1,2],true⟩,⟨[3,4,5],true⟩,⟨[0,1,2,3,4,5],false⟩]

private def cross : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

set_option maxHeartbeats 1600000 in
theorem dependent_nonduplicate_rows :
    solveCap 2 (equations,cross) = none ∧
    solveCap 2 (equations,cross.take 8) = none ∧
    solveRank 1 (equations,cross) = none ∧
    solveRank 2 (equations,cross) = some false ∧
    solveRank 2 (equations,cross.take 8) = some true := by
  decide +kernel

private def source (frame : CNF Nat) : CNF Nat :=
  ([(0,1,2,true),(3,4,5,true),(0,1,6,false),(6,2,7,false),(7,3,8,false),(8,4,5,false)] :
    List AffineCertificate.Gate).flatMap AffineCertificate.rows ++ frame

set_option maxHeartbeats 2600000 in
theorem raw_reduction_before_cap :
    (AffineAbsorption.reduce (source cross,[])).1.length = 3 ∧
    BinaryFrameMonomials.decideCNF 2 (source cross) = none ∧
    decideCNF 2 (source cross) = some false ∧
    decideCNF 2 (source (cross.take 8)) = some true := by
  decide +kernel

end CanonicalResidual.AffineRelativeBasis.Examples
