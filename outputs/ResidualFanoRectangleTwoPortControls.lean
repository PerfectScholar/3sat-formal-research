import ResidualFanoRectangleTwoPortNative
import ResidualFanoRectangleAutoControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Auto.Controls (first second twoDisjoint)
open Projection (packet)

set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

def wiring (twist : Bool) : CNF Nat :=
  Overlap.link 4 14 ++ CommonQuotient.rows 5 15 twist

def joined (twist : Bool) : CNF Nat := wiring twist ++ twoDisjoint

theorem coupled_layout (twist : Bool) :
    header (joined twist) = wiring twist ∧ (parts (joined twist)).length = 2 ∧
      ∀ s ∈ parts (joined twist),
        ((task (joined twist) s).1 = first ∨ (task (joined twist) s).1 = second) ∧
          (task (joined twist) s).2.length = 2 := by
  cases twist <;> decide +kernel

private theorem coupled_defined (twist : Bool) :
    ∃ b, run (joined twist) = some b ∧ (b = true ↔ (joined twist).Satisfiable) := by
  have shape := coupled_layout twist
  apply run_defined
  · rw [shape.1]
    cases twist <;> change (∀ r ∈ wiring _,r.length ≤ 2) <;> decide +kernel
  · intro s used
    have fromParts := shape.2.2 s used
    have short : (task (joined twist) s).2.length ≤ 2 := fromParts.2.le
    have empty : LocalBinary.Binary [] := fun _ h => (List.not_mem_nil h).elim
    rcases fromParts.1 with left | right
    · have same : task (joined twist) s = (first,(task (joined twist) s).2) := Prod.ext left rfl
      rw [same]
      exact summary_for_rectangle empty ((0,1,2),3) (ports := ([4],[5],[6])) (by decide +kernel) short
    · have same : task (joined twist) s = (second,(task (joined twist) s).2) := Prod.ext right rfl
      rw [same]
      exact summary_for_rectangle empty ((10,11,12),13) (ports := ([14],[15],[16])) (by decide +kernel) short

private theorem joined_sat : (joined false).Satisfiable :=
  ⟨fun v => decide (v < 4 ∨ (10 ≤ v ∧ v < 14)),by decide +kernel⟩

private theorem twisted_unsat : ¬ (joined true).Satisfiable := by
  rintro ⟨a,model⟩
  simp only [joined,wiring,twoDisjoint,CNF.eval_append,Bool.and_eq_true] at model
  have left : (packet (((0,1,2),3,4,5,6) : Site)).eval a = true := model.2.1
  have right : (packet (((10,11,12),13,14,15,16) : Site)).eval a = true := model.2.2
  have lEqual : a 4 = a 5 := ((Projection.equations_exact _ a).mp ((packet_pairs _ a).mp left).1).1
  have rEqual : a 14 = a 15 := ((Projection.equations_exact _ a).mp ((packet_pairs _ a).mp right).1).1
  have link := (Overlap.link_exact a 4 14).mp model.1.1
  have against := (CommonQuotient.rows_eval a 5 15 true).mp model.1.2
  have must : a 5 = a 15 := lEqual.symm.trans (link.trans rEqual)
  rw [must] at against
  cases h : a 15 <;> simp [SignedPropagationSubstitution.signedValue,h] at against

theorem automatic_two_port_opposite_decisions :
    run (joined false) = some true ∧ run (joined true) = some false := by
  obtain ⟨b,yes,yesExact⟩ := coupled_defined false
  obtain ⟨c,no,noExact⟩ := coupled_defined true
  exact ⟨yes.trans (congrArg some (yesExact.mpr joined_sat)),
    no.trans (congrArg some (Bool.eq_false_iff.mpr (fun h => twisted_unsat (noExact.mp h))))⟩

def threeExposed : CNF Nat := Overlap.link 4 20 ++ Overlap.link 5 21 ++ Overlap.link 6 22 ++ first

theorem three_names_are_outside_this_entry :
    (parts threeExposed).length = 1 ∧
    (∀ s ∈ parts threeExposed,(task threeExposed s).2.length = 3) ∧ run threeExposed = none := by
  decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort.Controls
