import ResidualWideRelativeContextElimination
import ResidualRelativePositiveBoundaryBarrierControls

namespace CanonicalResidual.CappedBoundaryCompiler.Controls

open Cslib.Logic.PL
open WideRelativeCompletion.Entry.Exterior (Batch Ready Report)
open WideRelativeCompletion.ContextElimination (eliminateCapped tryCapped)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def selected : Report := ([0],[[(0,false)],[(0,true)]],[[(0,false)]])

def withSign (sign : Bool) : Batch := ([[(0,true),(1,sign)]],[selected])

theorem selected_ready (sign : Bool) : Ready (withSign sign) := by
  have thin : ProjectedPins.Binary (withSign sign).1 := by
    intro c used
    change c ∈ [[(0,true),(1,sign)]] at used
    obtain rfl := List.mem_singleton.mp used
    rfl
  refine ⟨thin,?_⟩
  intro r seen
  obtain rfl := List.mem_singleton.mp seen
  refine ⟨fun p => ?_,fun p used => ?_⟩
  · change p ∈ [[(0,false)],[(0,true)]] ↔ p ∈ ProjectedPins.projection (withSign sign).1 [0]
    rw [ProjectedPins.projection_exact thin]
    constructor
    · intro h
      have exhibit (b : Bool) : ∃ a : Nat → Bool, (withSign sign).1.eval a = true ∧
          [(0,b)] = List.map (fun v => (v,a v)) [0] := by
        let a (v : Nat) := if v = 0 then b else sign
        exact ⟨a,by simp [withSign,a,CNF.eval_cons,Clause.eval_cons,Literal.eval],rfl⟩
      rcases List.mem_pair.mp h with rfl | rfl <;> apply exhibit
    · rintro ⟨a,_,eq⟩
      rw [eq]
      cases h : a 0 <;> simp [h]
  · change p ∈ [[(0,false)]] at used
    obtain rfl := List.mem_singleton.mp used
    exact List.mem_cons_self

private def residualAt (b : Batch) (a : Nat → Bool) : Option Bool :=
  (eliminateCapped 1 b selected).map (fun out => out.1.eval a)

/-- info: (true, some false, some true, some true) -/
#guard_msgs in
#eval ((WideRelativeCompletion.ContextElimination.eliminate (withSign false) selected).isNone,
  residualAt (withSign true) (fun _ => false), residualAt (withSign false) (fun _ => false),
  tryCapped 1 2 (withSign false) selected)

open CanonicalResidual.RelativePositiveBoundary.Barrier (source)
open CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage (reduce report)
open CanonicalResidual.RelativePositiveBoundary.Barrier.Controls (consistent inconsistent)

/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let yesReport := report (source inconsistent).2
  let noReport := report (source consistent).2
  ((eliminateCapped 5 (reduce inconsistent) yesReport).isNone,
    (eliminateCapped 6 (reduce inconsistent) yesReport).isSome,
    (eliminateCapped 6 (reduce consistent) noReport).isNone)

end CanonicalResidual.CappedBoundaryCompiler.Controls
