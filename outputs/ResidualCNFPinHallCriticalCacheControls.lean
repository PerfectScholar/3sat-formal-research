import ResidualCNFPinHallCriticalCofactor

namespace CanonicalResidual.CNFPinHall.CriticalCacheControls

open Cslib.Logic.PL

set_option maxRecDepth 13000
set_option maxHeartbeats 6200000

def leftRow : Clause Nat := [(0,true),(1,true),(3,true)]
def rightRow : Clause Nat := [(1,true),(2,true),(3,true)]
def hinge : CNF Nat := [leftRow,rightRow]

theorem equal_pair_deficits_different_cores :
    ([[],[0],[1],[2]] : List (List Nat)).map (fun p => deficit (hinge,p ++ [3])) = [0,0,0,0] ∧
    ([[0,1],[1,2],[0,2]] : List (List Nat)).map (fun p => deficit (hinge,p ++ [3])) = [1,1,1] ∧
    trim (hinge,[0,1,3]) = [leftRow] ∧ trim (hinge,[1,2,3]) = [rightRow] ∧
    trim (hinge,[0,2,3]) = [leftRow,rightRow] := by
  decide +kernel

def sharedQuery : AddNames := ((hinge,[1,3]),[0,2])
def unsharedQuery : AddNames := ((hinge,[3]),[0,2])

theorem hinge_uses_union_and_ordinary_fallback :
    summarizeNames sharedQuery = ((0,[]),[(1,[0]),(1,[1])]) ∧
    admitsUnion (summarizeNames sharedQuery) = true ∧
    chooseCore (sharedQuery,summarizeNames sharedQuery) = [leftRow,rightRow] ∧
    admitsUnion (summarizeNames unsharedQuery) = false ∧
    chooseCore (unsharedQuery,summarizeNames unsharedQuery) = [leftRow,rightRow] := by
  decide +kernel

def requests : List (Clause Nat) :=
  [[(0,true),(1,false),(2,true),(3,false)],[(0,false),(1,false),(2,true),(3,false)],[(9,true)]]

#eval batchCritical (sharedQuery,requests)

theorem replay_shared_sign_cases :
    batchCriticalCofactor (sharedQuery,requests) = [some true,some false,none] := by
  unfold batchCriticalCofactor
  rw [prepareCritical_exact]
  change (requests.map fun pins => solveCriticalOn
    (([1,3,0,2],trim (hinge,[1,3,0,2])),pins)) = _
  have actual : trim (hinge,[1,3,0,2]) = [leftRow,rightRow] := by decide +kernel
  rw [actual]
  decide +kernel

#print axioms equal_pair_deficits_different_cores
#print axioms hinge_uses_union_and_ordinary_fallback
#print axioms replay_shared_sign_cases

end CanonicalResidual.CNFPinHall.CriticalCacheControls
