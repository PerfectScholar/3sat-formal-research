import ResidualProbeSharedSeedPairTwoBoundarySaturation

/-! A parallel instance needs merged discovery and reaches a stable budget through repeated steps. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Function
open Leaves.Closure.Joint

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def fan : Edges := (List.range 7).flatMap fun j => [(0,j+2),(1,j+2)]

def afterZero : Edges :=
  (List.range 5).flatMap (fun j => [(0,j+4),(1,j+4)]) ++ [(0,0),(1,1)]

def afterPositive : Edges := [(0,4),(0,0),(0,0)]

private def twoSeeds : Pairing :=
  ((((0,2),1),[2]),(((0,3),1),[3]))

theorem same_boundary_two_seeds : twoSeeds ∈ pairs fan := by
  have one : (((0,2),1),[2]) ∈ catalog fan := by
    have candidate : ((0,2),1) ∈ candidates fan := by decide +kernel
    have label : region fan ((0,2),1) = [2] := by decide +kernel
    exact List.mem_map.mpr ⟨((0,2),1),candidate,by rw [label]⟩
  have two : (((0,3),1),[3]) ∈ catalog fan := by
    have candidate : ((0,3),1) ∈ candidates fan := by decide +kernel
    have label : region fan ((0,3),1) = [3] := by decide +kernel
    exact List.mem_map.mpr ⟨((0,3),1),candidate,by rw [label]⟩
  exact List.mem_flatMap.mpr ⟨_,one,List.mem_map.mpr ⟨_,two,rfl⟩⟩

theorem pair_zero : mergeProbe fan twoSeeds = some (afterZero,0) := by decide +kernel

theorem single_stalls : TwoBoundary.extra fan = none := by decide +kernel

theorem merged_zero : merged fan = some (afterZero,0) := by decide +kernel

private theorem joint_zero {g f : Edges} (one : TwoBoundary.extra g = none) (two : merged g = some (f,0)) :
    Neighborhood.step simplify ((g,0),false) = ((f,0),false) := by
  simp [Neighborhood.step,simplify,one,two]

theorem zero_step : Neighborhood.step simplify ((fan,0),false) = ((afterZero,0),false) :=
  joint_zero single_stalls merged_zero

theorem positive_step : Neighborhood.step simplify ((afterZero,0),false) = ((afterPositive,1),false) := by
  have first : TwoBoundary.extra afterZero = some (afterPositive,1) := by decide +kernel
  simp only [Neighborhood.step,Bool.false_eq_true,ite_false,simplify,first,Option.orElse,Nat.zero_add]

theorem finish_step : Neighborhood.step simplify ((afterPositive,1),false) = (([],2),false) := by
  decide +kernel

theorem fan_closed : close fan = ([],2) := by
  have fourth : Neighborhood.step simplify (([],2),false) = (([],2),true) := by decide
  have frozen : Neighborhood.step simplify (([],2),true) = (([],2),true) := rfl
  have four : (Neighborhood.step simplify)^[4] ((fan,0),false) = (([],2),true) := by
    rw [show (4 : Nat) = 1+1+1+1 from rfl,iterate_add_apply,iterate_add_apply,iterate_add_apply,
      iterate_one,zero_step,positive_step,finish_step,fourth]
  have fuel : (vertices fan).length+1 = 6+4 := by decide
  rw [close,Neighborhood.run,fuel,iterate_add_apply,four,iterate_fixed frozen]

theorem fan_budget_comparison :
    compact (fan,1) = none ∧ compact (fan,2) = some ([],0) := by
  constructor <;> simp [compact,applyPacket,fan_closed]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation.Coverage
