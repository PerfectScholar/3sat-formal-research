import ModThreeMixedDemandRawImageNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage.Replay

open Cslib.Logic.PL Cslib.Complexity
open Signatures (trace)

set_option maxHeartbeats 1850000
set_option maxRecDepth 17000
attribute [local irreducible] DemandFunction.solve ExclusiveChoice.verdict Signatures.trace

private def high : Nat := 2^100
private def sourceSat : CNF Nat := [[(high,true)]]
private def sourceUnsat : CNF Nat := [[(high,true)],[(high,false)]]

theorem sat_control : Sat (reduceRaw sourceSat) := by
  apply (reduceRaw_exact _).mpr
  refine ⟨?_,fun _ => true,rfl⟩
  intro row used
  obtain rfl := List.mem_singleton.mp used
  decide

theorem unsat_control : ¬ Sat (reduceRaw sourceUnsat) := by
  intro sat
  obtain ⟨_,a,model⟩ := (reduceRaw_exact _).mp sat
  cases hx : a high <;> simp [sourceUnsat,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx] at model

private def fallback (q : Problem) : Option Bool :=
  ExclusiveChoice.verdict q.1.width (trace q.1.width q.1.rows) q.2

theorem both_dispatch : DemandFunction.solve (reduceRaw sourceSat) = fallback (reduceRaw sourceSat) ∧
    DemandFunction.solve (reduceRaw sourceUnsat) = fallback (reduceRaw sourceUnsat) :=
  ⟨reduceRaw_exclusive_choice_dispatch _,reduceRaw_exclusive_choice_dispatch _⟩

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRawImage.Replay
