import ResidualSignedKernelAutarkyNative
import ResidualProjectedAffineDeficiencyBarrier
import ResidualProjectedScopeAffineFeedbackBarrier

namespace CanonicalResidual.SignedKernelAutarky.Controls

open Cslib.Logic.PL Finset DistinctSupports
open CNFPinHall.CofactorKeys
open CNFPinHall.AffineHallCore.Deficiency (dense_run_eq_prior)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

private def orientation : List Bool :=
  [false,false,true,false,true,true,true,false,true,true,false,false,false,true,true,true]

private def thirdSign : List Bool :=
  [true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true]

def row (flip : Bool) (i j : Nat) : Clause Nat :=
  let k := 4*i+j
  let b := orientation.getD k false
  [(i,if flip && k == 0 then !b else b),(4+j,!b),(8+(i+j)%4,thirdSign.getD k false)]

def family (flip : Bool) : CNF Nat := (List.range 4).flatMap fun i => (List.range 4).map (row flip i)

theorem same_names : (family false).map CNFPinHall.AffineHallCore.names =
    (family true).map CNFPinHall.AffineHallCore.names := by decide +kernel

theorem linear (flip : Bool) : HornPair.LinearThree (family flip) := by
  refine ⟨?_,?_⟩
  · intro r hr
    have checked : (family flip).all (fun c => decide (c.length = 3 ∧ (support c).card = 3)) = true := by
      cases flip <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked r hr)
  · intro r hr s hs ne
    have checked : (family flip).all (fun r => (family flip).all (fun s =>
        decide (r = s ∨ (support r ∩ support s).card ≤ 1))) = true := by
      cases flip <;> decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) s hs)).resolve_left ne

private theorem live_bound {flip : Bool} {v : Nat} (live : v ∈ (family flip).vars) : v < 12 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  have checked : (family flip).all (fun r => r.all (fun l => decide (l.1 < 12))) = true := by
    cases flip <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) (v,b) hl)

theorem dense (flip : Bool) : CNFPinHall.Dense (family flip) := by
  intro v hv
  have checked : (List.range 12).all (fun v =>
      decide (4 ≤ ((family flip).toFinset.filter fun r => v ∈ support r).card)) = true := by
    cases flip <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked v (List.mem_range.mpr (live_bound hv)))

theorem both_signs (flip : Bool) : PureSweep.BothSigns (family flip) := by
  intro v hv bit
  have checked : (List.range 12).all (fun v =>
      (family flip).any (fun r => r.contains (v,true)) && (family flip).any (fun r => r.contains (v,false))) = true := by
    cases flip <;> decide +kernel
  obtain ⟨up,down⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v (List.mem_range.mpr (live_bound hv)))
  have has : (family flip).any (fun r => r.contains (v,bit)) = true := by cases bit <;> assumption
  obtain ⟨r,hr,here⟩ := List.any_eq_true.mp has
  exact ⟨r,hr,List.contains_iff_mem.mp here⟩

theorem old_stalls (flip : Bool) : CNFPinHall.AffineHallCore.Deficiency.run (family flip) = none := by
  rw [dense_run_eq_prior (fun r hr => ((linear flip).1 r hr).1.le) (dense flip)]
  exact ScopePeel.AffineFeedback.dense_linear_decline (linear flip) (dense flip) (by cases flip <;> decide +kernel)

theorem both_sat (flip : Bool) : (family flip).Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  cases flip <;> decide +kernel

private def readout :=
  ((marked (family false,[])).length,(marked (family true,[])).length,
   (simplify (family false)).length,(simplify (family true)).length,
   run (family false),run (family true))

#guard readout == (8,0,0,16,some true,none)
#eval readout

private def protectedReadout := ((marked (family false,[0])).length,(erase (family false,[0])).length)

#guard protectedReadout == (0,16)
#eval protectedReadout

#print axioms same_names
#print axioms dense
#print axioms both_signs
#print axioms old_stalls
#print axioms both_sat

end CanonicalResidual.SignedKernelAutarky.Controls
