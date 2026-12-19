
import ResidualChainPrivateOccurrence
import ResidualChainResourceClass

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

private def blocked : CNF Nat := [[(0,true)],[(0,false)],[(0,true)]]
private def repair : CNF Nat := [[(0,true)],[(0,false),(1,true)],[(0,true)]]

theorem same_conflict_path :
    (ConflictTransversal.encode blocked).2 = (ConflictTransversal.encode repair).2 ∧
    (ConflictTransversal.encode repair).2 = [((0,0),(1,0)),((2,0),(1,0))] := by
  decide +kernel

theorem colours_decline_both :
    solve (compact blocked) = none ∧ solve (compact repair) = none := by
  decide +kernel

theorem opposite_answers :
    ¬ (compact blocked).Satisfiable ∧ (compact repair).Satisfiable := by
  rw [compact_sat,compact_sat]
  constructor
  · rintro ⟨a,model⟩
    cases val : a 0 <;> simp [blocked,CNF.eval_cons,Clause.eval_cons,Literal.eval,val] at model
  · exact ⟨fun _ => true,by decide +kernel⟩

#print axioms same_conflict_path
#print axioms colours_decline_both
#print axioms opposite_answers

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.Controls
