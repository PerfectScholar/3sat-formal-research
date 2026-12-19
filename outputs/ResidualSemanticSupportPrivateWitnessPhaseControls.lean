import ResidualSemanticSupportPrivateWitnessPhaseEntryNative
import ResidualThreePortEdges

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Controls

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open PairProjectionSupport (masks)

set_option maxHeartbeats 4600000
set_option maxRecDepth 19500

def splitOr : CNF Nat := [[(0,true),(1,true),(3,true)],[(2,true),(3,false)]]
def exterior : CNF Nat := [[(10,true),(11,false)]]
def region : Region := ([0,1,2],[3])
def whole : CNF Nat := exterior ++ splitOr
def profile : Profile := (certify 1 whole region).2

theorem no_common_witness :
    layout 1 whole region.1 region.2 = true ∧ passes 1 whole region.1 region.2 = false := by
  decide +kernel

theorem eight_phases_four_keys :
    (masks 3 region.1).length = 8 ∧ (keys profile.1).length = 4 ∧ profile.2.length = 4 := by
  decide +kernel

theorem ternary_summary_and_frame :
    summary profile = [[(0,true),(1,true),(2,true)]] ∧
      (certify 1 whole region).1 = exterior ++ [[(0,true),(1,true),(2,true)]] := by
  decide +kernel

theorem stored_witness_replay :
    lift profile [0,10] = some [0,10] ∧
      lift profile [2,10] = some [3,2,10] ∧
      lift profile [10] = none ∧ whole.eval ([3,2,10] : Names).contains = true := by
  decide +kernel

def equality : CNF Nat := [[(5,false),(11,true)],[(5,true),(11,false)]]
def equalityProfile : Profile := (certify 1 equality ([5],[11])).2

theorem dependent_neutral_recovered :
    passes 1 equality [5] [11] = false ∧ summary equalityProfile = [] ∧
      lift equalityProfile [] = some [] ∧ lift equalityProfile [5] = some [11,5] := by
  decide +kernel

theorem first_entry_makes_progress :
    (first 1 whole).isSome = true ∧ (step 1 whole).distinctVars.length < whole.distinctVars.length := by
  decide +kernel

theorem actual_entry_replies :
    attempt 1 whole = some true ∧
      attempt 1 [[(4,true)],[(4,false)]] = some false := by decide +kernel

theorem ternary_width_is_necessary (g : CNF Nat) (width : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a,GuardedCoreProjection.Projects g [0,1,2] a ↔ (summary profile).eval a = true := by
  let e : ThreePortEdges.Ports := (0,1,2)
  let bad : ThreePortEdges.Table := [(false,false,false)]
  have unique : (ThreePortEdges.names e).Nodup := by decide +kernel
  have fail : ThreePortEdges.covers bad = false := by decide +kernel
  have exactOR (a : Nat → Bool) : (summary profile).eval a = true ↔ ThreePortEdges.view e a ∉ bad := by
    rw [ternary_summary_and_frame.1]
    cases b₀ : a 0 <;> cases b₁ : a 1 <;> cases b₂ : a 2 <;>
      simp [e,bad,ThreePortEdges.view,CNF.eval_cons,Clause.eval_cons,Literal.eval,b₀,b₁,b₂]
  intro h
  exact ThreePortEdges.failure_no_binary unique fail g width (fun a => (h a).trans (exactOR a))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Controls
