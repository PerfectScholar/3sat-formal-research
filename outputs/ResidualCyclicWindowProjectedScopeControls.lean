import ResidualCyclicWindowProjectedScopeBoardNative
import ResidualScopeConsistencyExamples

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ProjectionWidth.RelativeBorder (Border Phase)
open PairProjection.ThreeBoundary (block)
open ScopeConsistency (close tetrahedron)

set_option maxHeartbeats 6500000
set_option maxRecDepth 9000

private def gadget (e : Border) (v : Nat) (bad : List Phase) : Formula :=
  [[(e.1,false),(v,true)],[(e.1,true),(v,false)]] ++ bad.map (block (v,e.2.1,e.2.2))

private def group (e : Border) (v : Nat) (bad : List Phase) : Formula :=
  [v,v+1,v+2,v+3].flatMap fun x => gadget e x bad

def chain : Formula :=
  group (0,1,2) 5 [(false,false,true),(false,true,false),(true,false,true)] ++
    group (1,2,3) 9 [(true,true,true)] ++
    group (2,3,4) 13 [(false,true,false),(true,false,false),(true,false,true)]

def pinned : Formula := chain ++ [[(2,true)]]

theorem chain_has_no_common_pair :
    ((board chain).all fun t => t.1.all ([0,1,2,3,4] : List Nat).contains) = true ∧
    (([0,1,2,3,4] : List Nat).filter fun v => (board chain).all fun t => t.1.contains v) = [2] := by decide +kernel

theorem chain_board_shape :
    (selected chain).length = 12 ∧
      (board chain).length = 3 ∧ ScopeConsistency.checkOrder ((board chain).map Prod.fst) = true := by decide +kernel

theorem chain_closed_is_binary : ScopeMarginals.check (close (board chain)) = true := by decide +kernel


/-- Replay the existing inconsistent parity tetrahedron through both new table exits. -/
theorem cyclic_route_declines :
    solveTables (ScopeConsistency.tables (tetrahedron true)) = none ∧ ¬ (tetrahedron true).Satisfiable := by
  let ts := ScopeConsistency.tables (tetrahedron true)
  have fixed : close ts = ts := ScopeConsistency.close_of_fixed (ScopeConsistency.tetrahedron_fixed true)
  have present : ScopeConsistency.emptyTable ts = false := by decide +kernel
  have order : ScopeConsistency.checkOrder (ts.map Prod.fst) = false := by decide +kernel
  have wide : ScopeMarginals.check ts = false := by decide +kernel
  change solveTables ts = none ∧ _
  exact ⟨by simp [solveTables,ScopeConsistency.test,finishClosed,fixed,present,order,wide],
    ScopeConsistency.tetrahedron_unsat⟩

#eval (SharedPairTables.solve chain,solve chain,SharedPairTables.solve pinned,solve pinned)
#eval (ScopeConsistency.attempt chain,ScopeMarginals.check (close (board chain)),attempt chain,attempt pinned)

#print axioms chain_has_no_common_pair
#print axioms chain_board_shape
#print axioms chain_closed_is_binary
#print axioms cyclic_route_declines

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedScopeBoard
