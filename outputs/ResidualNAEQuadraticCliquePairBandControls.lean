import ResidualNAEQuadraticCliquePairBandDiscovery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

private def triangle (target : Int) : Energy :=
  (target,[((1,2),3),((1,3),-2),((2,3),1)])

private def splitLabels (x : Nat) : Nat :=
  if x%2 = 0 then 8192+4*x else 2*x

private theorem split_labels_inj : Function.Injective splitLabels := by
  intro x y eq
  by_cases hx : x%2 = 0 <;> by_cases hy : y%2 = 0 <;>
    simp only [splitLabels,hx,hy,ite_true,ite_false] at eq <;> omega

private def reverseLabels (x : Nat) : Nat :=
  if x < 1000 then 2*(1000-x)+2^128 else 2*x+1

private theorem reverse_labels_inj : Function.Injective reverseLabels := by
  intro x y eq
  by_cases hx : x < 1000 <;> by_cases hy : y < 1000 <;>
    simp only [reverseLabels,hx,hy,ite_true,ite_false] at eq <;> omega

private def bandFirst (f : Nat → Nat) (e : Energy) : Energy :=
  let k := edge (f (anchor 8)) (f (mate 8))
  (e.1,(e.2.filter (fun r => r.1 == k)) ++ (e.2.filter (fun r => r.1 != k)))

private def trial (f : Nat → Nat) (target : Int) : Nat × Option (Int × Nat × Bool × Option Bool) :=
  let src := triangle target
  let image := bandFirst f (relabel f (pad src))
  (image.2.length,(recover image).map (fun r =>
    (r.1,r.2.length,sameEnergyCheck r (relabel (fun v => f (anchor (v+16))) src),Iteration.terminal r)))

#guard trial splitLabels (-6) == (703,some (-6,3,true,some true))
#guard trial reverseLabels (-7) == (703,some (-7,3,true,some false))

private def smaller : Energy :=
  (-55,scaffold 2 [(17,99),(31,7),(105,32)] [(17,99),(31,7)] ++ [((31,99),1)])

private def bothEnds : Energy :=
  (-36,scaffold 2 [(0,1),(2,3)] [] ++ [((0,2),1),((1,3),1)])

#guard (recover smaller).map (fun r => (r.1,r.2)) == some (-1,[((31,99),1)])
#guard (recover bothEnds).isNone

#eval (trial splitLabels (-6),trial reverseLabels (-7),(recover smaller).isSome,(recover bothEnds).isNone)

#print axioms split_labels_inj
#print axioms reverse_labels_inj

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
