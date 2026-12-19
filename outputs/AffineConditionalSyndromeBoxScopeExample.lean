import AffineConditionalSyndromeBoxScopePeel
import AffineConditionalSyndromeSupportPeelExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope

open Cslib Cslib.Logic.PL

def seed : Clause Nat := [(0,true),(1,true),(2,true)]

def localRows : CNF Nat :=
  [seed,[(0,false),(3,true),(4,true)],[(1,false),(2,true),(5,true)],[(1,true),(2,false),(5,false)]]

def cycle : CNF Nat := (MatchedFibre.ring 5).relabel (fun i => i+3)

def connected : CNF Nat := localRows ++ cycle

theorem charge_gap : (SupportPeel.costs [0,1,2] connected.zipIdx).sum = 9 ∧
    SupportPeel.select connected.zipIdx = none ∧ MatchedFibre.matched connected = false := by
  decide +kernel

theorem box_gap : accepts [0,1,2] connected.zipIdx = true := by
  decide +kernel

theorem box_leaves_cycle : (step connected.zipIdx).map Prod.fst = cycle := by
  have chosen : select connected.zipIdx = some (seed,0) := by
    have check : candidate connected.zipIdx (seed,0) = true :=
      Bool.and_eq_true_iff.mpr ⟨by decide, box_gap⟩
    have first : connected.zipIdx = (seed,0) :: connected.zipIdx.tail := rfl
    unfold select
    exact (congrArg (fun rs => rs.find? (candidate connected.zipIdx)) first).trans
      (List.find?_cons_of_pos check)
  rw [step,chosen,Option.elim_some]
  decide +kernel

theorem connected_has_all_targets (z : Word (Occurrence.marks connected).length) :
    z ∈ choices (Occurrence.marks connected).length (Occurrence.variableBlocks connected ++ Occurrence.clauseBlocks connected) := by
  obtain ⟨d,hd⟩ := MatchedFibre.offsets_cover connected z
  rw [← funext hd,SupportPeel.syndrome_model connected (by decide) d]
  apply (step_model connected.zipIdx d).mp
  apply SupportPeel.model_of_representatives (step connected.zipIdx) ?_ ?_ d
  · intro r hr
    have row := (step_sublist connected.zipIdx).subset hr
    have fromList : r.1 ∈ connected := by simpa using List.mem_map_of_mem (f := Prod.fst) row
    have width : ∀ c ∈ connected, c.length ≤ 3 := by decide
    exact width _ fromList
  · rw [box_leaves_cycle]
    refine ⟨fun i => i.val+3,fun _ _ eq => Fin.ext (Nat.add_right_cancel eq),?_⟩
    intro i
    simp [cycle,MatchedFibre.ring,CNF.relabel,Clause.relabel]

theorem boundary_cover : accepts [0,1] SupportPeel.equality.zipIdx = false := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope
