import ResidualHornSharedClosureNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1500000

private def forceFirst : Mixed := ([⟨[0,10],true⟩],[[(10,false)]])
private def passForward : Mixed := ([],[[(0,false),(1,true)]])
private def forbidLast : Mixed := ([],[[(1,false)]])
private def useLast : Mixed := ([],[[(1,false),(2,true)]])
private def cooperation : Blocks := [forceFirst,passForward,useLast]
private def contradiction : Blocks := [forceFirst,passForward,forbidLast]

theorem propagation_controls :
    (shared cooperation).length = 2 ∧
    advance 1 (cooperation,shared cooperation) (shared cooperation) = [1] ∧
    closure 1 (cooperation,shared cooperation) = [] ∧
    solve 1 cooperation = some true ∧ solve 1 contradiction = some false := by
  decide +kernel

private def forceWithPrivate (v : Nat) : Mixed := ([⟨[0,v],true⟩],[[(v,false)]])
private def severalBlocks : Blocks := [11,12,13,14,15].map forceWithPrivate

theorem local_cap_control :
    (severalBlocks.flatMap Prod.fst).length = 5 ∧
    severalBlocks.all (fun b => decide (b.1.length ≤ 1)) = true ∧
    solve 1 severalBlocks = some true := by
  decide +kernel

private def oddShared : Mixed := ([⟨[0,1],true⟩],[])
private def atMostOne : Mixed := ([],[[(0,false),(1,false)]])
private def stalled : Blocks := [oddShared,atMostOne]

theorem stalled_control :
    solve 1 stalled = none ∧ (∃ a,boardModel stalled a) := by
  refine ⟨by decide +kernel,fun v => v == 0,?_⟩
  intro b hb
  simp only [stalled,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun e he => by
      change e ∈ [⟨[0,1],true⟩] at he
      rcases List.mem_singleton.mp he with rfl
      rfl,rfl⟩
  · exact ⟨(fun _ h => nomatch h),rfl⟩

theorem stalled_not_meet_closed : ¬ MeetClosed oddShared (shared stalled) := by
  intro closed
  let a : Cofactor.Assignment := fun v => v == 0
  let c : Cofactor.Assignment := fun v => v == 1
  have models (w : Cofactor.Assignment) (he : (⟨[0,1],true⟩ : AffineRows.Eqn).Holds w) :
      Trace oddShared (shared stalled) w := by
    refine ⟨w,⟨?_,rfl⟩,fun _ _ => rfl⟩
    intro e h
    change e ∈ [⟨[0,1],true⟩] at h
    rcases List.mem_singleton.mp h with rfl
    exact he
  obtain ⟨w,good,agrees⟩ := closed a c (models a rfl) (models c rfl)
  have zero : w 0 = false := agrees 0 (by decide)
  have one : w 1 = false := agrees 1 (by decide)
  have eqn := good.1 ⟨[0,1],true⟩ (by decide)
  change ([0,1].map w).sum = true at eqn
  simp [zero,one,Bool.add_eq_xor] at eqn

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedClosure
