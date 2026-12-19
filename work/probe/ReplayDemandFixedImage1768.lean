import ModThreeMixedDemandFixedImageNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage.Replay

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 2650000
set_option maxRecDepth 21000

private def high : Nat := 2^100
private def sourceSat : CNF Nat := [[(high,true)]]
private def sourceUnsat : CNF Nat := [[(high,true)],[(high,false)]]

theorem sat_on_fixed_image : Fixed (reduce sourceSat) ∧ Satisfiable (reduce sourceSat) := by
  refine ⟨reduce_fixed _,(reduce_exact _).mpr ⟨?_,?_⟩⟩
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    decide
  · exact ⟨fun _ => true,rfl⟩

theorem unsat_on_fixed_image : Fixed (reduce sourceUnsat) ∧ ¬ Satisfiable (reduce sourceUnsat) := by
  refine ⟨reduce_fixed _,fun h => ?_⟩
  obtain ⟨_,a,model⟩ := (reduce_exact _).mp h
  cases hx : a high <;> simp [sourceUnsat,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx] at model

private def distinctFixture : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def repeatedFixture : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(0,false),(0,false)]]

theorem distinct_replay_fixed :
    DemandSupport.step (build (frame distinctFixture)) (demands distinctFixture) = demands distinctFixture ∧
    DemandFunction.settle (frame distinctFixture) (demands distinctFixture) = none := by
  decide +kernel

theorem repeated_loses_option :
    DemandSupport.step (build (frame repeatedFixture)) (demands repeatedFixture) =
      [[label (0,1),label (0,2)],[label (1,0),label (1,1),label (1,2)]] := by
  decide +kernel

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFixedImage.Replay
