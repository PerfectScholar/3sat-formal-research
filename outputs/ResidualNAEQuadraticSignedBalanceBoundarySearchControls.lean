import ResidualNAEQuadraticSignedBalanceBoundarySearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundarySearch.Controls

open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 20000000
set_option maxRecDepth 35000

def row (ns ws : List Nat) : Vertices :=
  (ns.zip ws).flatMap (fun p=>List.replicate p.2 (p.1,true))

def left : Balances := [row [0,1,2,3,4] [2,1,1,1,1],row [0,1,2,3,4] [1,3,2,1,1]]
def right : Balances := [row [0,1,5,6,7] [2,1,1,1,1],row [0,1,5,6,7] [1,1,2,1,1]]
def global : Balances := left++right

theorem structural_gap :
    RankTwo.reduce global=none ∧ Articulation.Closure.findCut global=none ∧
      (parts global (0,1)).length=2 := by decide +kernel

theorem prior_local_tests_live :
    ReducedReach.localLive global=true ∧
      PrimitiveModFour.consistent ([((0,1),false)],global)=true ∧
      PrimitiveModFour.consistent ([((0,1),true)],global)=true := by decide +kernel

theorem local_blocks_live :
    ReducedReach.solve 3 ([],left)=some true ∧ ReducedReach.solve 3 ([],right)=some true := by decide +kernel

theorem boundary_rejection : probeAt 3 global (0,1)=some false := by decide +kernel

theorem discovered_rejection : solveRows 3 global=some false := by
  have found := solve_rows_covered 3 global (0,1) (by decide +kernel) (by rw [boundary_rejection]; rfl)
  have no : ¬∃ a : Nat→Bool,HoldsBalances a global := by
    intro h
    exact Bool.false_ne_true ((probe_at_exact 3 global (0,1) false boundary_rejection).mpr h)
  cases h : solveRows 3 global with
  | none => simp [h] at found
  | some b =>
    cases b with
    | false => rfl
    | true => exact (no ((solve_rows_exact 3 global true h).mp rfl)).elim

#print axioms structural_gap
#print axioms prior_local_tests_live
#print axioms local_blocks_live
#print axioms boundary_rejection
#print axioms discovered_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundarySearch.Controls
