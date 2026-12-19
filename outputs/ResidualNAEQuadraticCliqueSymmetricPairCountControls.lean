import ResidualNAEQuadraticCliqueSymmetricPairCountExtrema

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts

set_option maxRecDepth 28000
set_option maxHeartbeats 8500000

private def pairName (i : Nat) : Key := (2*i,2*i+1)

private def roster (n : Nat) : List Key := (List.range n).map pairName

private def instanceRows (n : Nat) (lock : Int) (w : Key → Int) : List Coupling :=
  (roster n).map (uniformRow lock) ++ (pairs (List.range n)).flatMap (fun ij =>
    [uniformRow (w ij) ((pairName ij.1).1,(pairName ij.2).1),
     uniformRow (w ij) ((pairName ij.1).2,(pairName ij.2).2)])

private def twoWeight (ij : Key) : Int :=
  if ij.2 < 3 then 8 else if 3 ≤ ij.1 then 16 else 24

private def skew (ij : Key) : Int := if ij == (0,3) then 25 else twoWeight ij

private def six (w : Int) : List Coupling := instanceRows 6 w twoWeight

private def groups (w : Int) : Model := discover (six w) (roster 6)

theorem six_class_sizes :
    (groups (-24)).1.1.length = 3 ∧ (groups (-24)).1.2.length = 3 := by decide

theorem dense_fits : fits (six (-24)) (roster 6) (groups (-24)) = true := by decide

theorem dense_exact_zero :
    netReaches (groups (-24)) 0 = true ∧ netReaches (groups (-24)) (-1) = false := by decide

theorem weak_exact_minus_twelve :
    netReaches (groups (-23)) (-12) = true ∧ netReaches (groups (-23)) (-13) = false := by decide

private def witness (v : Nat) : Bool := [1,3,5,6,8,10].contains v

theorem weak_witness : defectEnergy (six (-23)) (roster 6) witness = -12 := by decide

theorem four_count_resolves :
    let rs := instanceRows 4 (-3) (fun _ => 4)
    TernaryProfile.minimumValue (TernaryProfile.input rs (roster 4)) = none ∧
      netCheck rs (roster 4) = true := by decide

theorem skew_rejected :
    let rs := instanceRows 6 (-24) skew
    TernaryProfile.minimumValue (TernaryProfile.input rs (roster 6)) = none ∧
      fits rs (roster 6) (discover rs (roster 6)) = false := by decide

theorem active_extremes : netChoice 4 1 4 = (0,0) ∧ netChoice 4 (-1) 4 = (2,2) := by decide

private def inspect (w : Int) : Bool × Option Int × Bool :=
  (RootDebit.Peel.iteratedCheck (six w) (roster 6),
    TernaryProfile.minimumValue (TernaryProfile.input (six w) (roster 6)),netCheck (six w) (roster 6))

private def solveControl (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeWithNetCounts (t,six (-24))).map (fun q =>
    (q.1,q.2.length,Iteration.terminalWithin 6 q))

#eval (inspect (-24),inspect (-23),(six (-24)).length,solveControl (-432),solveControl (-433))

#print axioms six_class_sizes
#print axioms dense_fits
#print axioms dense_exact_zero
#print axioms weak_exact_minus_twelve
#print axioms weak_witness
#print axioms four_count_resolves
#print axioms skew_rejected
#print axioms active_extremes

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts
