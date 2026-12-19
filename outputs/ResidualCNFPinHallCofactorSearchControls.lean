import ResidualCNFPinHallCofactorSearch

namespace CanonicalResidual.CNFPinHall.CofactorKeys.Controls

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def source : CNF Nat :=
  [[(0,true),(4,false),(5,false)],[(0,false),(4,false),(5,false)],
   [(1,true),(4,false),(5,true)],[(2,true),(4,true),(5,false)],[(3,true),(4,true),(5,true)],
   [(6,true),(4,true),(7,true)],[(6,true),(4,false),(7,false)]]

def scope : List Nat := [0,1,2,3,6]

def pins (switch loose close extra : Bool) : Clause Nat :=
  [(0,switch),(1,false),(2,loose),(3,close),(6,extra)]

def requests : List (Clause Nat) :=
  [pins true false true true,pins false false true true,pins true true true true,
    pins true false false true,pins true false false false,[(99,true)]]

def input : CriticalBatch := (((source,scope),[]),requests)

def classified : Queries := classify ((scope,source),requests)

theorem direct_calls_bounded_by_distinct_keys (bodies : CNF Nat) (qs : List Indexed) :
    ((evaluate (bodies,distinctKeys qs)).filter fun e => e.2.1).length ≤ (distinctKeys qs).length ∧
      ((evaluate (bodies,distinctKeys qs)).map Prod.fst).Nodup := by
  have visited := evaluate_keys (bodies,distinctKeys qs)
  have count : (evaluate (bodies,distinctKeys qs)).length = (distinctKeys qs).length := by
    simpa only [List.length_map,List.length_reverse] using congrArg List.length visited
  refine ⟨count ▸ List.length_filter_le _ _,?_⟩
  rw [visited]
  change (distinctKeys qs).reverse.Nodup
  rw [List.nodup_reverse]
  unfold distinctKeys
  apply List.nodup_dedup

theorem dictionary_and_signatures :
    (prepareBook (scope,source)).1.length = 6 ∧
    classified.2.2.map Prod.snd =
      [some [0,1,2],some [0,1,2],some [0,1],some [0,1,2,3],
        some [0,1,2,3,4,5],none] ∧
    distinctKeys classified.2.2 = [[0,1,2],[0,1],[0,1,2,3],[0,1,2,3,4,5]] := by
  decide +kernel

theorem direct_and_reused_verdicts :
    evaluate (classified.2.1,distinctKeys classified.2.2) =
      [([0,1,2,3,4,5],(false,some false)),([0,1,2,3],(true,some false)),
        ([0,1],(false,some true)),([0,1,2],(true,some true))] := by
  decide +kernel

theorem reversed_makes_four_calls :
    ((evaluate (classified.2.1,(distinctKeys classified.2.2).reverse)).filter
      fun e => e.2.1).length = 4 := by
  decide +kernel

theorem replay_shared_batch :
    batchShared input = [some true,some true,some true,some false,some false,none] := by
  unfold batchShared
  rw [prepareCritical_exact]
  have retained : trim (source,scope) = source := by decide +kernel
  change useTable (classify ((scope,trim (source,scope)),requests)) = _
  rw [retained]
  decide +kernel

#print axioms direct_calls_bounded_by_distinct_keys
#print axioms dictionary_and_signatures
#print axioms direct_and_reused_verdicts
#print axioms reversed_makes_four_calls
#print axioms replay_shared_batch

end CanonicalResidual.CNFPinHall.CofactorKeys.Controls
