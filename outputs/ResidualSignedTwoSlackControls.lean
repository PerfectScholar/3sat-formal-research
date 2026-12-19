import ResidualSignedTwoSlackNative
import ResidualSignedSingleSlackControls

namespace CanonicalResidual.SignedKernelAutarky.TwoSlack.Controls

open Cslib.Logic.PL Matrix
open scoped Matrix
open SignedKernelAutarky.Controls (family)
open SingleSlack (Indices row_sum_at leftBasis free)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def doubleFlip : CNF Nat := (family true).set 1 [(0,true),(5,true),(9,true)]

private def direction (v : Nat) : ℚ := if v < 8 then 1 else 0

theorem double_slack : Admissible (doubleFlip,[]) (fun i => direction (columns (doubleFlip,[]))[i.val]) := by
  let p : Problem := (doubleFlip,[])
  let x : Vec p := fun i => direction (columns p)[i.val]
  let first : Indices p := ⟨0,by decide⟩
  let second : Indices p := ⟨1,by decide⟩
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
  have rows : p.1.zipIdx.all (fun r => decide
      (rowSum direction r.1 = (if r.2 = 0 then 2 else 0) + (if r.2 = 1 then 2 else 0))) = true := by
    decide +kernel
  change Admissible p x
  refine Or.inr (Or.inr ⟨first,second,2,2,by decide,by norm_num,by norm_num,?_⟩)
  funext i
  rw [row_sum_at p x i,identify,Pi.add_apply]
  have zipped : (p.1[i.val],i.val) ∈ p.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  have value := of_decide_eq_true (List.all_eq_true.mp rows _ zipped)
  change rowSum direction p.1[i.val] = (if i.val = 0 then 2 else 0) + (if i.val = 1 then 2 else 0) at value
  simpa [Pi.single_apply,Fin.ext_iff,first,second,eq_comm] using value

private def compared (f : CNF Nat) :=
  let p : Problem := (f,[])
  let old := leftBasis p
  ((List.range f.length).filter (free old), ((generators p).filter (fun w => w.any (· != 0))).length,
    (SingleSlack.marked p).length,(marked p).length,(simplify f).length,SingleSlack.run f,run f)

#guard compared (family true) == ([0],3,8,10,0,some true,some true)
#guard compared doubleFlip == ([],9,0,12,0,none,some true)
#eval (compared (family true),compared doubleFlip)

#print axioms double_slack

end CanonicalResidual.SignedKernelAutarky.TwoSlack.Controls
