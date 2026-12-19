import ResidualConditionalHornGroupedAffineQuotientHeadCover
import ResidualConditionalHornGroupedAffineQuotientResidualControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 42000
set_option maxHeartbeats 9400000

def gateOrder (x y z : Nat) : Rows :=
  [ [(x,true),(y,true),(z,true)]
  , [(x,true),(y,false),(z,false)]
  , [(z,false),(x,false),(y,true)]
  , [(y,false),(x,false),(z,true)] ]

def original : Rows :=
  AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (3,4,5,true)

def reordered : Rows := gateOrder 0 1 2 ++ gateOrder 3 4 5

private theorem order_equivalent (x y z : Nat) (a : Nat → Bool) :
    (gateOrder x y z).eval a = (AffineCertificate.rows (x,y,z,true)).eval a := by
  simp only [gateOrder,AffineCertificate.rows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
    Clause.eval_nil,Bool.or_false,Bool.and_true,Bool.not_true]
  ac_rfl

theorem same_models (a : Nat → Bool) : reordered.eval a = original.eval a := by
  simp only [reordered,original,CNF.eval_append,order_equivalent]

theorem selected_counts :
    (selected reordered).length = 8 ∧ (heads (layouts reordered)).length = 48 ∧
    (selected ([[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)]] : Rows)).length = 1 := by
  decide +kernel

theorem reordered_base : TwoSAT.solve (frame reordered) = true := by decide +kernel

theorem original_base_rejects : TwoSAT.solve (frame original) = false := by decide +kernel

theorem original_selected_unresolved :
    attemptWith Orientation.decideHorn original = none := by decide +kernel

theorem reordered_horn_unrecognized : Orientation.decideHorn reordered = none := by decide +kernel

theorem reordered_without_branches : attemptWith (fun _ => none) reordered = some true := by
  have width : reordered.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  unfold attemptWith start
  rw [ite_eq_left width]
  exact ite_eq_left reordered_base

theorem previous_head_scan_unresolved : Residual.attemptWith Orientation.decideHorn reordered = none := by
  decide +kernel

def allReject : Rows :=
  [[(0,true),(1,true),(2,true)],[(0,false)],[(1,false)],[(2,false)]]

theorem all_reject_control :
    TwoSAT.solve (frame allReject) = false ∧
    (votes (fun _ => none) allReject).all rejects = true ∧
    attemptWith (fun _ => none) allReject = some false := by
  decide +kernel

theorem retained_positive : solve Residual.Controls.raw = some true :=
  solveWith_retains horn_sound Residual.Controls.raw_accepted

theorem retained_negative : solve Residual.Controls.rawBad = some false :=
  solveWith_retains horn_sound Residual.Controls.raw_refuted

#print axioms same_models
#print axioms selected_counts
#print axioms reordered_base
#print axioms original_base_rejects
#print axioms original_selected_unresolved
#print axioms reordered_horn_unrecognized
#print axioms reordered_without_branches
#print axioms previous_head_scan_unresolved
#print axioms all_reject_control
#print axioms retained_positive
#print axioms retained_negative

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Controls
