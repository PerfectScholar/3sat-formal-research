import ResidualNAEQuadraticCliqueParityQuotientNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.Controls

open Iteration (Feasible)

private def petersen (target : Int) : Energy :=
  (target,[((0,1),2),((1,2),2),((2,3),2),((3,4),2),((0,4),2),((5,7),2),((7,9),2),((6,9),2),
    ((6,8),2),((5,8),2),((0,5),2),((1,6),2),((2,7),2),((3,8),2),((4,9),2)])

private def mixed (target : Int) : Energy :=
  let bs : Blocks := [([0,1],2),([2,3,4],2),([5,6,7],2),([8,9,10],2)]
  (target,compact (blockRows Prod.fst (fun b c => if rep b = 0 || rep c = 0 then 0 else 1) bs))

private def beyondBlocks : Blocks := [([0,1],1),([2,3],1)]

private def beyondDominance : Energy := (-6,blockRows Prod.fst (fun _ _ => 2) beyondBlocks)

theorem beyond_dominance_feasible : Feasible beyondDominance := by
  refine ⟨fun x => decide (x < 2),?_⟩
  have empty : pairs ([] : List Nat) = [] := rfl
  norm_num [beyondDominance,beyondBlocks,blockRows,uniform,TwoClasses.crossing,energyCost,
    couplingCost,uniformRow,edge,product,spin,empty]

theorem unguarded_reduction_fails :
    Feasible beyondDominance ∧ ¬ Feasible
      (beyondDominance.1 + credit beyondBlocks,blockRows (oddNames ∘ Prod.fst) (fun _ _ => 2) beyondBlocks) := by
  refine ⟨beyond_dominance_feasible,?_⟩
  intro ⟨a,below⟩
  change energyCost a [] ≤ (-4 : ℚ) at below
  norm_num [energyCost] at below

#guard (cubicPrefix (petersen (-18))).1 == -6
#guard (discover (cubicPrefix (petersen (-18))).2).map (fun b => (b.1.length,b.2)) == [(2,2),(2,2),(2,2)]
#guard reduce (cubicPrefix (petersen (-18))) == some (0,[])
#guard reduce (cubicPrefix (petersen (-19))) == some (-1,[])
#guard run 30 (petersen (-18)) == some true
#guard run 30 (petersen (-19)) == some false

#guard (reduce (mixed (-9))).map (fun r => (r.1,r.2.length)) == some (-1,3)
#guard (reduce (mixed (-10))).map (fun r => (r.1,r.2.length)) == some (-2,3)
#guard run 66 (mixed (-9)) == some true
#guard run 66 (mixed (-10)) == some false
#guard reduce beyondDominance == none

#eval (reduce (cubicPrefix (petersen (-18))),run 30 (petersen (-18)),run 30 (petersen (-19)))
#eval (reduce (mixed (-9)),run 66 (mixed (-9)),run 66 (mixed (-10)),reduce beyondDominance)

#print axioms beyond_dominance_feasible
#print axioms unguarded_reduction_fails

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.Controls
