import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotReplay

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

def control (recenter : Bool) : Query :=
  ([if recenter then (6,3,5) else (5,3,6),(3,2,5),(4,6,5),(1,2,1),
    (4,6,2),(2,5,5),(0,5,4),(3,1,2)],0,1)

theorem equal_control_scopes :
    (control false).1.map (fun t => (Pivot.rowNames t).toFinset) =
      (control true).1.map (fun t => (Pivot.rowNames t).toFinset) := by decide

theorem control_pinned (recenter : Bool) : Pinned (control recenter) := by
  let a (v : Nat) : Bool := v != 1
  refine ⟨a,?_,rfl,rfl⟩
  intro r hr
  cases recenter <;>
    (simp only [control,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hr;
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl)

theorem plain_control_closed : Pivot.pick (control false).1 (control false).2 = none := by decide +kernel

theorem control_trim_fixed (recenter : Bool) : trim (control recenter) = control recenter := by
  cases recenter
  · rw [replay_trim_exact (n := 7) (by decide : scope 7 (control false) = true)]
    decide +kernel
  · rw [replay_trim_exact (n := 7) (by decide : scope 7 (control true) = true)]
    decide +kernel

private def afterThree := exterior (control false) 3
private def afterSix := exterior afterThree 6
private def afterTwo := exterior afterSix 2

theorem first_control_picks :
    pick (control false) = some 3 ∧ pick afterThree = some 6 ∧
      pick afterSix = some 2 ∧ pick afterTwo = some 5 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [replay_pick_exact (n := 7) (by decide : scope 7 (control false) = true)]
    decide +kernel
  · rw [replay_pick_exact (n := 7) (by decide : scope 7 afterThree = true)]
    decide +kernel
  · rw [replay_pick_exact (n := 7) (by decide : scope 7 afterSix = true)]
    decide +kernel
  · rw [replay_pick_exact (n := 7) (by decide : scope 7 afterTwo = true)]
    decide +kernel

theorem after_four_empty : (step^[4]) (control false) = ([],0,1) := by
  obtain ⟨p0,p1,p2,p3⟩ := first_control_picks
  have a : step (control false) = afterThree := by simp [step,p0,afterThree]
  have b : step afterThree = afterSix := by simp [step,p1,afterSix]
  have c : step afterSix = afterTwo := by simp [step,p2,afterTwo]
  have d : step afterTwo = ([],0,1) := by rw [step,p3]; rfl
  change step (step (step (step (control false)))) = _
  rw [a,b,c,d]

theorem second_control_no_pick : pick (control true) = none := by
  rw [replay_pick_exact (n := 7) (by decide : scope 7 (control true) = true)]
  decide +kernel

theorem controls_core :
    core (control false) = ([],0,1) ∧ core (control true) = control true := by
  constructor
  · rw [core,control_trim_fixed]
    change (step^[4+4]) (control false) = ([],0,1)
    rw [Function.iterate_add_apply,after_four_empty]
    exact Function.iterate_fixed (show step ([],0,1) = ([],0,1) by rfl) 4
  · rw [core,control_trim_fixed]
    exact Function.iterate_fixed (show step (control true) = control true by simp [step,second_control_no_pick]) _

theorem zero_cap_accepts_first : solve 0 (control false) = some true := by
  have noWires : Wires.wires (control false).1 = [] := by decide
  have enrichFixed : WireSeed.enrich (control false) = control false := by simp [WireSeed.enrich,noWires]
  have emptyDecision : Components.solve 0 ([],0,1) = some true := by decide
  simp [solve,enrichFixed,controls_core.1,emptyDecision]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
