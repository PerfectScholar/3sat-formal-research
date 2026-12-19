import ResidualCNFParityEliminationMatchingOccurrencePreparedWitness
import ResidualCNFParityEliminationMatchingOccurrenceWitnessCount

/-! A single sign flip changes the number of source slots that can be chosen,
while the cycle extension and the exact count of shared components stay fixed. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL

set_option maxHeartbeats 1800000
set_option maxRecDepth 11600

private def slotControl (b : Bool) : CNF Nat := [[(0,true),(0,b)],[(0,true)]]

private theorem control_width (b : Bool) : WidthThree (slotControl b) := by
  intro r used
  simp only [slotControl,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp

private theorem control_repeated (b : Bool) : RepeatedNames (slotControl b) := by
  intro v used
  have key : v = 0 := by simpa [slotControl,CNF.vars] using used
  subst v
  simp [slotControl,CNF.vars]

private def originalChoice (b : Bool) (k : Fin 2) : Positions (slotControl b) := fun i =>
  if first : i.val = 0 then ⟨k.val,by simpa [slotControl,first] using k.isLt⟩
  else ⟨0,by
    have bound : i.val < 2 := i.isLt
    have second : i.val = 1 := by omega
    simp [slotControl,second]⟩

private theorem original_low_true (b : Bool) :
    SlotAgreement (slotControl b) (originalChoice b 0) (fun _ => true) := by
  intro i
  fin_cases i <;> rfl

private theorem original_high_true :
    SlotAgreement (slotControl true) (originalChoice true 1) (fun _ => true) := by
  intro i
  fin_cases i <;> rfl

private theorem original_singleton (p : Positions (slotControl false))
    (agrees : SlotAgreement (slotControl false) p (fun _ => true)) : p = originalChoice false 0 := by
  funext i
  fin_cases i
  · have got := agrees ⟨0,by decide⟩
    let j := p ⟨0,by decide⟩
    change true = ([(0,true),(0,false)] : Clause Nat)[j.val].2 at got
    have selectedLow : j.val = 0 := by
      change Fin 2 at j
      have either : j.val = 0 ∨ j.val = 1 := by have bound := j.isLt; omega
      rcases either with zero | one
      · exact zero
      · have wrong := got
        have key : j = 1 := Fin.ext one
        rw [key] at wrong
        cases wrong
    exact Fin.ext selectedLow
  · apply Fin.ext
    have bound : (p ⟨1,by decide⟩).val < 1 := (p ⟨1,by decide⟩).isLt
    change (p ⟨1,by decide⟩).val = 0
    omega

private def accepted (b : Bool) (p : MenuPicks (boundedImage (slotControl b))) : Prop :=
  CompatibleMenus (boundedImage (slotControl b)) p ∧
    SlotAgreement (slotControl b).toThreeOccurrence (decodePrepared (control_width b) p) (fun _ => true)

theorem same_sign_two_prepared_witnesses :
    ∃ p q : MenuPicks (boundedImage (slotControl true)), p ≠ q ∧ accepted true p ∧ accepted true q := by
  obtain ⟨p,⟨legalP,sourceP,fitP⟩,_⟩ := unique_prepared_witness (control_width true) (original_low_true true)
  obtain ⟨q,⟨legalQ,sourceQ,fitQ⟩,_⟩ := unique_prepared_witness (control_width true) original_high_true
  refine ⟨p,q,fun same => ?_,⟨legalP,fitP⟩,⟨legalQ,fitQ⟩⟩
  rw [same,sourceQ] at sourceP
  have unequal := congrArg (fun w : Positions (slotControl true) => (w ⟨0,by decide⟩).val) sourceP
  cases unequal

theorem opposite_sign_unique_prepared_witness :
    ∃! p : MenuPicks (boundedImage (slotControl false)), accepted false p := by
  obtain ⟨p,⟨legalP,_,fitP⟩,unique⟩ := unique_prepared_witness (control_width false) (original_low_true false)
  refine ⟨p,⟨legalP,fitP⟩,?_⟩
  rintro q ⟨legalQ,fitQ⟩
  obtain ⟨a,good,_,agree⟩ := prepared_witness_recovers (control_width false) legalQ
  have common := agree (fun _ => true) fitQ
  have orig : SlotAgreement (slotControl false) (prefixPositions (slotControl false)
      (decodePrepared (control_width false) q)) (fun _ => true) := by
    intro i
    exact (common _ (selected_var_mem _ _)).symm.trans (good i)
  exact unique q ⟨legalQ,original_singleton _ orig,fitQ⟩

theorem control_witnesses_double_two (b : Bool) (p : MenuPicks (boundedImage (slotControl b)))
    (fit : accepted b p) : (doubledLabels (boundedImage (slotControl b)) p).card = 2 :=
  every_numbered_menu_doubles_source_count (control_width b) (control_repeated b) p fit.1

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
