import ResidualWidePairReification
import ResidualWidePairCapacityReplay

namespace CanonicalResidual.WidePairSupport.Reification.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open OneRowAbsorption (ready)
open Capacity.Replay (guarded wheel wheel_unsat)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

private def forcedClash : CNF Nat := [[(0,true)],[(1,true)],[(2,true)],
  [(0,false),(1,false),(2,false)],[(0,true),(3,true),(4,true)]]

private theorem original_frame_model : (base wheel).eval (fun _ => false) = true := by decide +kernel

private theorem positive_scope : (alphabet wheel).all (fun l => l.2) = true := by decide +kernel

theorem wheel_binary_sat : (base (compile wheel)).Satisfiable := by
  refine ⟨fun _ => false,(frame_attach_iff wheel (ready wheel) _).mpr ⟨original_frame_model,?_⟩⟩
  intro l used _ _ holds _
  have sign := List.all_eq_true.mp positive_scope l used
  exact (Bool.false_ne_true (holds.trans sign)).elim

theorem compiled_wheel_unsat : ¬ (compile wheel).Satisfiable := by
  rintro ⟨a,model⟩
  exact wheel_unsat ⟨a,(compile_eval wheel a).symm.trans model⟩

private def profile (f : CNF Nat) : Nat × Nat × Nat × Nat × Option Bool × Option Bool :=
  let compiled := compile f
  ((prepare f).2.2.length,(ready f).length,(prepare compiled).2.2.length,(ready compiled).length,
    Capacity.inspect f,Capacity.inspect compiled)

def verify : IO Unit := do
  let guardedCounts := profile guarded
  let wheelCounts := profile wheel
  let flags := ((prepare forcedClash).1,(prepare (compile forcedClash)).1)
  let forcedVerdicts := (profile forcedClash).2.2.2.2
  if guardedCounts != (185,183,183,183,some false,some false) ||
      wheelCounts != (264,264,264,264,none,none) || flags != (false,true) ||
      forcedVerdicts != (some false,some false) then
    throw (IO.userError s!"Unexpected reification profiles: {repr (guardedCounts,wheelCounts,flags)}")
  IO.println s!"Guarded seed / close / compiled seed / compiled close: {repr guardedCounts}"
  IO.println s!"Odd wheel: {repr wheelCounts}; binary frame remains satisfiable"
  IO.println s!"Forced clash binary conflict flag: {repr flags}; capacity stays UNSAT"

#eval verify

end CanonicalResidual.WidePairSupport.Reification.Replay
