import ResidualPhaseChoiceTwoSupport
import ResidualPhaseChoiceFunctionalContractControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport.Controls

open Cslib.Logic.PL
open FunctionalContract (Arc)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

theorem disequality_decides :
    decideResidual (TwoSupport.sweep (FunctionalContract.Controls.exampleState false true)) = some true := by
  decide +kernel

theorem equality_decides :
    decideResidual (TwoSupport.sweep (FunctionalContract.Controls.exampleState false false)) = some false := by
  decide +kernel

private def anchor : Domain := ([(0,true),(1,true)],0)
private def target : Domain := ([(0,true),(1,true),(2,true)],1)
private def left : Domain := ([(0,true)],2)
private def right : Domain := ([(0,true)],3)
private def blocker : Domain := ([(0,true)],4)
private def arc : Arc := (anchor,target)
private def pair : Edge := ((2,(0,true)),(3,(0,true)))

private def directed (a b : Choice) : Bool :=
  match a.1,b.1 with
  | 0,1 => b.2.1 != (if a.2.1 == 0 then 2 else 0)
  | 0,4 => a.2.1 == 1
  | 1,2 => a.2.1 != 2
  | 1,3 => a.2.1 != 1
  | _,_ => true

private def contrast : State :=
  let ds := [anchor,target,left,right,blocker]
  let cs := options ds
  (ds,cs.flatMap fun a => (cs.filter fun b => directed a b && directed b a).map (a,·))

theorem guard_is_necessary :
    remote arc pair = true ∧
    possible contrast.2 arc pair = true ∧
    fits contrast.2 (offer anchor (1,true)) pair = true ∧
    hasExtension contrast.2 target (offer anchor (1,true)) pair = false ∧
    eligible contrast arc = false := by
  decide +kernel

private def survivor (i : Nat) : ℕ × Bool := (if i = 0 then 1 else 0,true)

theorem unchecked_projection_satisfiable : Model (eliminate contrast arc) := by
  let t := eliminate contrast arc
  have domains : t.1.all (fun d => decide (survivor d.2 ∈ d.1)) = true := by decide +kernel
  have links : t.1.all (fun d => t.1.all (fun e =>
    (d.2 == e.2) || allowed t.2 (offer d (survivor d.2)) (offer e (survivor e.2)))) = true := by
    decide +kernel
  refine ⟨survivor,fun d hd => of_decide_eq_true (List.all_eq_true.mp domains d hd),?_⟩
  intro d hd e he diff
  simpa [beq_iff_eq,diff] using List.all_eq_true.mp (List.all_eq_true.mp links d hd) e he

theorem guarded_source_unsatisfiable : ¬ Model contrast := by
  rintro ⟨w,domains,links⟩
  have ha : anchor ∈ contrast.1 := by decide +kernel
  have hr : target ∈ contrast.1 := by decide +kernel
  have hd : left ∈ contrast.1 := by decide +kernel
  have he : right ∈ contrast.1 := by decide +kernel
  have hf : blocker ∈ contrast.1 := by decide +kernel
  have aMem : w 0 = (0,true) ∨ w 0 = (1,true) := by simpa [anchor] using domains anchor ha
  have rMem : w 1 = (0,true) ∨ w 1 = (1,true) ∨ w 1 = (2,true) := by simpa [target] using domains target hr
  have dVal : w 2 = (0,true) := by simpa [left] using domains left hd
  have eVal : w 3 = (0,true) := by simpa [right] using domains right he
  have fVal : w 4 = (0,true) := by simpa [blocker] using domains blocker hf
  have aVal : w 0 = (1,true) := by
    rcases aMem with zero | one
    · have hit := links anchor ha blocker hf (by decide)
      change allowed contrast.2 (offer anchor (w 0)) (offer blocker (w 4)) = true at hit
      rw [zero,fVal] at hit
      exact False.elim (Bool.false_ne_true hit)
    · exact one
  rcases rMem with zero | one | two
  · have hit := links anchor ha target hr (by decide)
    change allowed contrast.2 (offer anchor (w 0)) (offer target (w 1)) = true at hit
    rw [aVal,zero] at hit
    exact Bool.false_ne_true hit
  · have hit := links target hr right he (by decide)
    change allowed contrast.2 (offer target (w 1)) (offer right (w 3)) = true at hit
    rw [one,eVal] at hit
    exact Bool.false_ne_true hit
  · have hit := links target hr left hd (by decide)
    change allowed contrast.2 (offer target (w 1)) (offer left (w 2)) = true at hit
    rw [two,dVal] at hit
    exact Bool.false_ne_true hit

end CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport.Controls
