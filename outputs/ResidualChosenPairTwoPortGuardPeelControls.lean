import ResidualChosenPairTwoPortGuardPeelCut

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.Controls

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Bits admits)

set_option maxRecDepth 20500
set_option maxHeartbeats 8500000

def link (v : Nat) : Rows :=
  [[(0,true),(v,false)],[(0,false),(v,true)],[(v,true),(1,false)],[(v,false),(1,true)]]

def pins (b : Bool) : Rows := [[(0,true)],[(1,b)]]

def exampleWith (b : Bool) : Rows := pins b ++ link 2 ++ link 3

theorem two_guarded_arms_extend_one_port_coverage :
    PhaseMerge.prepare (exampleWith true) = exampleWith true ∧
      (selected (exampleWith true,(0,1))).length = 2 ∧ cut (exampleWith true,(0,1)) = pins true ∧
      best (exampleWith true) = some (pins true) := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),by decide +kernel,beq_iff_eq.mp (by decide +kernel),
    beq_iff_eq.mp (by decide +kernel)⟩

theorem mismatched_guard_refutes_unguarded_deletion :
    summarize (link 2,(0,1)) = some (some false) ∧
      (selected (exampleWith false,(0,1))).isEmpty = true ∧
      ¬ (exampleWith false).Satisfiable ∧ (pins false).Satisfiable := by
  refine ⟨by decide +kernel,by decide +kernel,?_,⟨fun v => v == 0,by decide +kernel⟩⟩
  rintro ⟨a,model⟩
  have each := (CNF.eval_eq_true_iff ..).mp model
  have port₁ := each [(0,true)] (by decide)
  have port₂ := each [(1,false)] (by decide)
  have bits₁ : a 0 = true := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using port₁
  have bits₂ : a 1 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using port₂
  have bridge := each [(0,false),(2,true)] (by decide)
  have bits₃ : a 2 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,bits₁] using bridge
  have contradiction := each [(2,false),(1,true)] (by decide)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,bits₂,bits₃] at contradiction

def spare : Rows := [[(0,true),(1,false),(2,true)]]

theorem chosen_pair_can_miss_a_free_source :
    summarize (spare,(0,1)) = some (some false) ∧
      ∀ b : Bits, admits (spare,(0,1)) b := by
  refine ⟨by decide +kernel,?_⟩
  intro b
  let a (v : Nat) := if v = 0 then b.1 else if v = 1 then b.2 else true
  have model : spare.eval a = true := (CNF.eval_eq_true_iff ..).mpr (by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,true),by decide,rfl⟩)
  exact ⟨a,model,rfl,rfl⟩

def localArm : Rows := [[(0,true),(2,false),(1,true)]]
def equalityGuard : Rows := [[(0,true),(1,false)],[(0,false),(1,true)]]

theorem external_path_must_not_fix_local_phase :
    summarize (localArm,(0,1)) = some none ∧
      summarize (localArm ++ equalityGuard,(0,1)) = some (some false) := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#print axioms two_guarded_arms_extend_one_port_coverage
#print axioms mismatched_guard_refutes_unguarded_deletion
#print axioms chosen_pair_can_miss_a_free_source
#print axioms external_path_must_not_fix_local_phase

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.Controls
