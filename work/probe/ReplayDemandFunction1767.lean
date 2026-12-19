import ModThreeMixedDemandFunction
import ReplayDemandSupport1766

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction.Replay

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open ExclusiveChoice (Scope Demands Hits)
open DemandSupport.Replay (groups cycle agreeingCycle)

set_option maxHeartbeats 11500000
set_option maxRecDepth 46000

theorem first_implications :
    plan (build cycle) [0,1,2] [3,4,5] = some [[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)]] := by
  decide +kernel

theorem second_excludes_all_source_options :
    let p := setup cycle groups
    let s := step p ([],groups)
    plan (build (context p s)) [0,1,2] [6,7,8] = some [[(0,false)],[(1,false)],[(2,false)]] := by
  decide +kernel

theorem removes_two_demands : (close (setup cycle groups) groups).2.length = 1 := by
  decide +kernel

theorem cycle_closed_unsat : settleClosed cycle groups = some false := by
  decide +kernel

theorem old_cycle_decided : settle cycle groups = some false := by
  rw [settle,DemandSupport.close,Function.iterate_fixed DemandSupport.Replay.cycle_all_supported]
  exact cycle_closed_unsat

theorem agreeing_cycle_sat : settle agreeingCycle groups = some true := by
  have supported : DemandSupport.step (build agreeingCycle) groups = groups := by decide +kernel
  rw [settle,DemandSupport.close,Function.iterate_fixed supported]
  decide +kernel

private def palette := List.finRange 3
private def verts := List.finRange 4
private def key (v : Fin 4) (c : Fin 3) := 3*v.val+c.val

private def forbid (i j : Nat) : Clause Nat := [(i,false),(j,false)]

private def group (v : Fin 4) : Scope := palette.map (key v)

private def hardDemands : Demands := verts.map group

private def localFrame (v : Fin 4) : CNF Nat :=
  [forbid (key v 0) (key v 1),forbid (key v 0) (key v 2),forbid (key v 1) (key v 2)]

private def edgeFrame (v w : Fin 4) : CNF Nat := palette.map fun c => forbid (key v c) (key w c)

private def hard : CNF Nat :=
  (verts.flatMap localFrame) ++ verts.flatMap fun v => (verts.filter (v < ·)).flatMap (edgeFrame v)

theorem hard_pair_support_fixed : DemandSupport.step (build hard) hardDemands = hardDemands := by
  decide +kernel

theorem hard_no_function : select (setup hard hardDemands) ([],hardDemands) = none := by
  decide +kernel

theorem hard_pass_declines : settle hard hardDemands = none := by
  have fixed : step (setup hard hardDemands) ([],hardDemands) = ([],hardDemands) := by
    simp only [step,hard_no_function,Option.elim_none]
  simp only [settle,DemandSupport.close,Function.iterate_fixed hard_pair_support_fixed,
    settleClosed,close,Function.iterate_fixed fixed]
  change DemandSupport.settle (hard ++ []) hardDemands = none
  rw [List.append_nil,DemandSupport.settle,DemandSupport.close,Function.iterate_fixed hard_pair_support_fixed]
  decide +kernel

theorem hard_unsat : ¬ ∃ a : Nat → Bool,CNF.eval a hard = true ∧ ∀ ds ∈ hardDemands,Hits ds a := by
  classical
  rintro ⟨a,ha,hits⟩
  have every (v : Fin 4) : ∃ c : Fin 3,a (key v c) = true := by
    have used : group v ∈ hardDemands := List.mem_map_of_mem (List.mem_finRange v)
    obtain ⟨i,hi,on⟩ := hits (group v) used
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨c,on⟩
  choose colors chosen using every
  have differ {v w : Fin 4} (order : v < w) : colors v ≠ colors w := by
    intro same
    have row : forbid (key v (colors v)) (key w (colors v)) ∈ hard := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨v,List.mem_finRange v,List.mem_flatMap.mpr ⟨w,?_,?_⟩⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange w,decide_eq_true order⟩
      · exact List.mem_map_of_mem (List.mem_finRange (colors v))
    have h := (CNF.eval_eq_true_iff ..).mp ha _ row
    rw [show colors v = colors w from same] at h
    have hv : a (key v (colors w)) = true := same ▸ chosen v
    simp [forbid,Clause.eval_cons,Literal.eval,hv,chosen w] at h
  have inj : Function.Injective colors := by
    intro v w h
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact differ lt h
    · exact differ gt h.symm
  have impossible := Fintype.card_le_of_injective colors inj
  simp at impossible

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction.Replay
