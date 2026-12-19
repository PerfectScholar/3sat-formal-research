import ResidualNAEQuadraticCliqueSymmetricPairRootNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit

open Cslib.LinearAlgebra
open scoped Matrix BigOperators

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private def pivot : Key := (0,1)

private def triangle : List Key := [(2,3),(4,5)]

private def path : List Key := [(6,7),(8,9),(10,11)]

private def roster : List Key := pivot :: (triangle ++ path)

private def joinedRows (w : Int) : List Coupling :=
  roster.map (uniformRow (-2)) ++
    [((0,2),3),((1,3),3),((0,4),3),((1,5),3),((2,4),3),((3,5),3),
      ((0,6),w),((1,7),w),((6,8),3),((7,9),3),((8,10),3),((9,11),3)]

private def out : List Coupling := [((0,2),6),((0,4),6),((0,6),2),((2,4),6),((6,8),6),((8,10),6)]

theorem triangle_rational_price :
    ((ratSolve (MatrixGuard.system (joinedRows 1) pivot triangle)).solution.map (fun x => x.getD 0 0)) =
      some (18/7 : ℚ) := by
  let es := joinedRows 1
  let sys := MatrixGuard.system es pivot triangle
  change (ratSolve sys).solution.map (fun x => x.getD 0 0) = _
  have known : (ratSolve sys).solution.isSome = true := by decide
  cases h : (ratSolve sys).solution with
  | none => simp [h] at known
  | some x =>
    have solution := (ratSolve_spec sys).1 x h
    let y : Fin 2 → ℚ := fun i => x.getD (i.val+1) 0
    obtain ⟨solves,read⟩ := (MatrixGuard.system_solution es pivot triangle _).mp solution.2
    change MatrixGuard.block es triangle *ᵥ y = MatrixGuard.column es pivot triangle at solves
    have a₀ : MatrixGuard.block es triangle (0 : Fin 2) (0 : Fin 2) = 4 := by decide
    have a₁ : MatrixGuard.block es triangle (0 : Fin 2) (1 : Fin 2) = 3 := by decide
    have a₂ : MatrixGuard.block es triangle (1 : Fin 2) (0 : Fin 2) = 3 := by decide
    have a₃ : MatrixGuard.block es triangle (1 : Fin 2) (1 : Fin 2) = 4 := by decide
    have b₀ : MatrixGuard.column es pivot triangle (0 : Fin 2) = 3 := by decide
    have b₁ : MatrixGuard.column es pivot triangle (1 : Fin 2) = 3 := by decide
    have first := congrFun solves (0 : Fin 2)
    have second := congrFun solves (1 : Fin 2)
    change (∑ i : Fin 2, MatrixGuard.block es triangle (0 : Fin 2) i * y i) = _ at first
    change (∑ i : Fin 2, MatrixGuard.block es triangle (1 : Fin 2) i * y i) = _ at second
    rw [Fin.sum_univ_two,a₀,a₁,b₀] at first
    rw [Fin.sum_univ_two,a₂,a₃,b₁] at second
    change x.getD 0 0 = ∑ i : Fin 2, (MatrixGuard.column es pivot triangle i)*y i at read
    rw [Fin.sum_univ_two,b₀,b₁] at read
    have value : x.getD 0 0 = (18/7 : ℚ) := by linarith only [first,second,read]
    rw [Option.map_some,value]

theorem separate_debits :
    branches (joinedRows 1) (triangle ++ path) = [triangle,path] ∧
    matrixDebit (joinedRows 1) pivot triangle = some 2 ∧
    cutDebit (joinedRows 1) pivot triangle = some 10 ∧
    matrixDebit (joinedRows 1) pivot path = none ∧
    cutDebit (joinedRows 1) pivot path = some 2 := by decide

theorem joined_control :
    MatrixGuard.combinedCheck (joinedRows 1) roster = false ∧
    acceptRoot (joinedRows 1) roster pivot = true ∧
    recognizeByRoot (-32,joinedRows 1) = some (-20,out) ∧
    recognizeByRoot (-33,joinedRows 1) = some (-21,out) := by decide

private def witness (v : Nat) : Bool := [0,3,7,8,11].contains v

theorem overspent_root :
    acceptRoot (joinedRows 2) roster pivot = false ∧ defectEnergy (joinedRows 2) roster witness = -2 := by decide

#eval (MatrixGuard.combinedCheck (joinedRows 1) roster,acceptRoot (joinedRows 1) roster pivot,
  (recognizeByRoot (-32,joinedRows 1)).bind (Iteration.terminalWithin 6),
  (recognizeByRoot (-33,joinedRows 1)).bind (Iteration.terminalWithin 6),
  acceptRoot (joinedRows 2) roster pivot,defectEnergy (joinedRows 2) roster witness)

#print axioms triangle_rational_price
#print axioms separate_debits
#print axioms joined_control
#print axioms overspent_root

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit
