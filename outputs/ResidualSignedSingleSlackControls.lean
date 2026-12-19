import ResidualSignedSingleSlackNative
import ResidualSignedKernelAutarkyControls

namespace CanonicalResidual.SignedKernelAutarky.SingleSlack.Controls

open Cslib.Logic.PL Matrix
open scoped Matrix
open SignedKernelAutarky.Controls (family)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private def direction (v : Nat) : ℚ := if v < 8 then 1/2 else 0

theorem flipped_unit_slack : ∃ x : Vec (family true,[]),
    (table (family true,[])).toMatrix *ᵥ x = Pi.single (⟨0,by decide⟩ : Indices (family true,[])) 1 := by
  let p : Problem := (family true,[])
  let x : Vec p := fun i => direction (columns p)[i.val]
  have coverage : (List.range 8).all (fun v => (columns p).contains v) = true := by decide +kernel
  have identify : interpret p x = direction := by
    funext v
    by_cases present : v ∈ columns p
    · obtain ⟨i,hi,read⟩ := List.getElem_of_mem present
      rw [← read]
      exact interpret_at p x ⟨i,hi⟩
    · have outside : ¬ v < 8 := fun inRange => present (List.contains_iff_mem.mp
        (List.all_eq_true.mp coverage v (List.mem_range.mpr inRange)))
      rw [interpret_outside p x present,direction,ite_eq_right outside]
  have rows : p.1.zipIdx.all (fun r => decide (rowSum direction r.1 = if r.2 = 0 then 1 else 0)) = true := by
    decide +kernel
  refine ⟨x,?_⟩
  funext i
  rw [row_sum_at p x i,identify]
  have zipped : (p.1[i.val],i.val) ∈ p.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  have value := of_decide_eq_true (List.all_eq_true.mp rows _ zipped)
  change rowSum direction p.1[i.val] = (if i.val = 0 then 1 else 0) at value
  simpa only [Pi.single_apply,Fin.ext_iff] using value

private def released (flip : Bool) : List Nat :=
  let p : Problem := (family flip,[])
  let left := leftBasis p
  (List.range p.1.length).filter (free left)

private def readout :=
  (released false,released true,(marked (family false,[])).length,(marked (family true,[])).length,
   (simplify (family true)).length,SignedKernelAutarky.run (family true),run (family true))

#guard readout == ([],[0],8,8,0,none,some true)
#eval readout

#print axioms flipped_unit_slack

end CanonicalResidual.SignedKernelAutarky.SingleSlack.Controls
