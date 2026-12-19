import ResidualConditionalHornFactoredFeedback
import ResidualConditionalHornFactoredHorn
import ResidualConditionalHornFeedbackControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 24500
set_option maxHeartbeats 9500000

theorem four_port_learned :
    advance Feedback.Controls.wide start = ([blocker Feedback.Controls.fourTrue],none) :=
  by decide +kernel

theorem four_port_resolved :
    Feedback.close Feedback.Controls.wide = start ∧
      close Feedback.Controls.wide = ([blocker Feedback.Controls.fourTrue],some false) :=
  ⟨Feedback.Controls.width_cap_stalls_at_four_ports,by decide +kernel⟩

def linkedFour : Rows := Feedback.Controls.fourPortHorn ++
  Feedback.Controls.fourPorts.flatMap (fun v => [[(v,true),(9,true)],[(v,true),(9,false)]])

theorem source_entry_refutes_linked_four : run linkedFour = some false := by decide +kernel

def repairable : Config :=
  ([[(0,true)],[(1,true)],[(2,true)]],
    [(Feedback.Controls.fourPortHorn,Feedback.Controls.fourPorts)],Feedback.Controls.fourPorts)

theorem source_model_remains_available : (close repairable).2 = some true := by decide +kernel

def sharedRows : Rows :=
  [[(0,false),(1,false),(2,false),(3,true)],[(0,false),(1,false),(2,false),(4,true)]]

theorem two_denials_share_two_gates :
    (table sharedRows).length = 2 ∧ (pack sharedRows).length = 4 ∧ (pack sharedRows).IsHorn := by
  refine ⟨by decide +kernel,by decide +kernel,pack_horn ?_⟩
  intro r hr
  simp only [sharedRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp [Clause.IsHorn]

#print axioms four_port_learned
#print axioms four_port_resolved
#print axioms source_entry_refutes_linked_four
#print axioms source_model_remains_available
#print axioms two_denials_share_two_gates

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.Controls
