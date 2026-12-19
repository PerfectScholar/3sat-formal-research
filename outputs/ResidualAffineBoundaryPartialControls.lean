import ResidualAffineBoundaryPartialSolver
import ResidualAffineBoundaryCoverDiscoveryControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (pin_holds Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open Discovery.Controls (block border block_projection found_interfaces recognized)

set_option maxHeartbeats 65000
set_option maxRecDepth 16000

attribute [local irreducible] summary afterCut probe solve Discovery.compile

def unit : CNF Nat := [[(0,true)]]

def pinnedState (b : Bool) : State := ([pin (0,b)],unit)

theorem pinned_exact (b : Bool) : Satisfiable (pinnedState b) ↔ b = true := by
  constructor
  · rintro ⟨a,board,clause⟩
    have h : a 0 = b := (pin_holds ..).mp (board _ List.mem_cons_self)
    have good : a 0 = true := by simp [pinnedState,unit] at clause; exact clause
    exact h.symm.trans good
  · rintro rfl
    use fun _ => true
    simp [pinnedState,AffineSystem.Holds,pin_holds,unit]

theorem protects_previous_board (b : Bool) : Satisfiable (onCut (pinnedState b) []) ↔ b = true := by
  rw [← pinned_exact b]
  constructor
  · rintro ⟨a,on⟩
    obtain ⟨w,source,_⟩ := (onCut_exact (pinnedState b) [] a).mp on
    exact ⟨w,source⟩
  · rintro ⟨a,on⟩
    exact ⟨a,(onCut_exact (pinnedState b) [] a).mpr ⟨a,on,fun _ _ => rfl⟩⟩

private theorem project_without_frame (a : Assignment) : Projects unit [] a := by
  exact ⟨fun _ => true,rfl,fun _ mem => (List.not_mem_nil mem).elim⟩

theorem ignoring_frame_loses_conflict : ∃ H,
    summary (unit,[]) = some H ∧ Satisfiable ((pinnedState false).1 ++ H,[]) ∧ ¬ Satisfiable (pinnedState false) := by
  have shape : Eligible (unit,[]) := Or.inl (by simp [LocalBinary.Binary,unit])
  have all : ProjectedAffine (unit,[]) [] := by
    refine ⟨by simp [Support.Local],fun a => ⟨fun _ => project_without_frame a,?_⟩⟩
    simp [AffineSystem.Holds]
  have someH := (summary_complete (unit,[])).mpr ⟨shape,[],all⟩
  cases found : summary (unit,[]) with
  | none => simp [found] at someH
  | some H =>
    refine ⟨H,rfl,?_,fun h => Bool.noConfusion ((pinned_exact false).mp h)⟩
    let a : Assignment := fun _ => false
    have on := ((summary_exact found).2 a).mpr (project_without_frame a)
    exact ⟨a,(AffineRelativeBasis.holds_append ..).mpr
      ⟨by simp [pinnedState,AffineSystem.Holds,pin_holds,a],on⟩,rfl⟩

def choice : Clause Nat := [(0,true),(1,true),(2,true)]

def mixed (sign : Bool) : CNF Nat := choice :: Discovery.Controls.source sign

def mixedNetwork (sign : Bool) : Distributed.Network := ([choice],[block 3 false,block 7 sign])

theorem mixed_layout (sign : Bool) : Automatic.layout (mixed sign,border) = mixedNetwork sign := by
  cases sign <;> decide +kernel

private theorem mixed_interfaces (sign : Bool) : Distributed.boundary (mixedNetwork sign) (block 3 false) = border ∧
    Distributed.boundary (mixedNetwork sign) (block 7 sign) = border := by
  cases sign <;> decide +kernel

theorem old_trial_declines (sign : Bool) : Discovery.trial (mixed sign,border) = none := by
  have no : cells (base (mixedNetwork sign)) = none := by cases sign <;> decide +kernel
  have baseNo : summary (base (mixedNetwork sign)) = none := by simp only [summary,no,Option.bind_none]
  have notReady : ¬ Ready (mixedNetwork sign) := by
    intro ready
    have accepted := (summary_complete (base (mixedNetwork sign))).mpr ready.1
    rw [baseNo] at accepted
    exact Bool.false_ne_true accepted
  have stopped : Discovery.compile (mixedNetwork sign) = none := by
    cases h : Discovery.compile (mixedNetwork sign) with
    | none => rfl
    | some G => exact (notReady ((Discovery.compile_complete _).mp (by simp only [h,Option.isSome_some]))).elim
  simp only [Discovery.trial,mixed_layout,stopped,Option.map_none]

private theorem block_reports (sign : Bool) :
    (summary (block 3 false,border)).isSome = true ∧ (summary (block 7 sign,border)).isSome = true := by
  have old := (recognized sign).2
  have a := old (block 3 false) (by simp [Discovery.Controls.network])
  have b := old (block 7 sign) (by simp [Discovery.Controls.network])
  change Admitted (block 3 false,Distributed.boundary (Discovery.Controls.network sign) (block 3 false)) at a
  change Admitted (block 7 sign,Distributed.boundary (Discovery.Controls.network sign) (block 7 sign)) at b
  rw [(found_interfaces sign).1] at a
  rw [(found_interfaces sign).2] at b
  exact ⟨(summary_complete (block 3 false,border)).mpr a,(summary_complete (block 7 sign,border)).mpr b⟩

theorem one_retained_clause (sign : Bool) : (onCut ([],mixed sign) border).2 = [choice] := by
  obtain ⟨ha,hb⟩ := block_reports sign
  have first : (response (mixedNetwork sign) (block 3 false)).isSome = true := by
    simpa only [response,region,(mixed_interfaces sign).1] using ha
  have second : (response (mixedNetwork sign) (block 7 sign)).isSome = true := by
    simpa only [response,region,(mixed_interfaces sign).2] using hb
  rw [onCut,mixed_layout]
  change [choice] ++ List.flatMap kept [(block 3 false,response (mixedNetwork sign) (block 3 false)),
    (block 7 sign,response (mixedNetwork sign) (block 7 sign))] = [choice]
  simp only [List.flatMap_cons,List.flatMap_nil,kept,first,second,ite_true,List.append_nil]

private theorem mixed_layout_eval (sign : Bool) (a : Assignment) :
    (Distributed.formula (mixedNetwork sign)).eval a = true ↔ (mixed sign).eval a = true := by
  have p := Automatic.layout_perm (mixed sign,border)
  rw [mixed_layout sign] at p
  simp only [CNF.eval_eq_true_iff,p.mem_iff]

theorem mixed_sat (sign : Bool) : (mixed sign).Satisfiable ↔ sign = false := by
  constructor
  · rintro ⟨a,model⟩
    exact (Discovery.Controls.source_satisfiable sign).mp ⟨a,(CNF.eval_eq_true_iff ..).mpr
      fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_cons_of_mem _ hr)⟩
  · rintro rfl
    let a : Assignment := fun v => v == 0 || v == 1
    have known (f : CNF Nat) (seen : f ∈ (mixedNetwork false).2) :
        Projects f (Distributed.boundary (mixedNetwork false) f) a := by
      rcases List.mem_cons.mp seen with rfl | tail
      · rw [(mixed_interfaces false).1]
        exact (block_projection (by decide) false a).mpr rfl
      · obtain rfl := List.mem_singleton.mp tail
        rw [(mixed_interfaces false).2]
        exact (block_projection (by decide) false a).mpr rfl
    have base : (mixedNetwork false).1.eval a = true := rfl
    obtain ⟨b,model,_⟩ := (Distributed.glue a).mp ⟨base,known⟩
    exact ⟨b,(mixed_layout_eval false b).mp model⟩

attribute [local irreducible] trialCut finishOne onCut trim in
private theorem single_replies (q : CNF Nat × List Nat)
    (fewer : (onCut ([],q.1) q.2).2.length < q.1.length)
    (small : (trim (onCut ([],q.1) q.2)).2.length ≤ 1) : ∃ answer, afterCut q = some answer := by
  have entry : trialCut (([],q.1),q.2) = some (trim (onCut ([],q.1) q.2)) := by
    simp only [trialCut,ite_eq_left fewer]
  unfold afterCut
  simp only [entry,Option.bind_some,finishOne,ite_eq_left small]
  exact ⟨_,rfl⟩

private theorem mixed_cut_replies (sign : Bool) : ∃ answer, afterCut (mixed sign,border) = some answer := by
  have fewer : (onCut ([],mixed sign) border).2.length < (mixed sign).length := by
    rw [one_retained_clause]
    cases sign <;> decide +kernel
  have one : (trim (onCut ([],mixed sign) border)).2 = [choice] := one_retained_clause sign
  have small : (trim (onCut ([],mixed sign) border)).2.length ≤ 1 := by
    simpa only [one,List.length_cons,List.length_nil] using (Nat.le_refl 1)
  exact single_replies (mixed sign,border) fewer small

theorem mixed_after_cut (sign : Bool) : afterCut (mixed sign,border) = some (!sign) := by
  obtain ⟨answer,ret⟩ := mixed_cut_replies sign
  have bit : sign = false ↔ (!sign) = true := by cases sign <;> decide
  have same : answer = !sign := Bool.eq_iff_iff.mpr
    ((afterCut_exact (q := (mixed sign,border)) ret).trans ((mixed_sat sign).trans bit))
  simpa only [same] using ret

theorem mixed_solved (sign : Bool) : solve (mixed sign) = some (!sign) := by
  have listed : border ∈ Automatic.candidates (mixed sign) := by cases sign <;> decide +kernel
  exact solve_retains_probe (f := mixed sign)
    (probe_retains_cut (f := mixed sign) (cut := border) listed (mixed_after_cut sign))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Controls
