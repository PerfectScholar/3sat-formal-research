import ResidualIncidencePhaseIdentificationContextual

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (sharedRows)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def exterior (sign : Bool) : Clause' := [(2,sign),(3,true),(4,true)]

def left : Clause' := [(2,true),(3,true)]

def right : Clause' := [(2,true),(4,true)]

def gate : Clause' := [(5,true)]

def body : Rows := [[(0,true),(2,true),(3,true)],[(1,false),(2,true),(4,true)],
  [(0,false),(1,true),(5,true)]]

def exampleOf (sign : Bool) : Rows := exterior sign :: body

def joint : Rows := [[(2,true),(3,true),(6,true)],[(2,true),(4,true),(6,false)]]

def splitExample : Rows := joint ++ body

def shape : Banks := (([left],[left,right]),([gate],[right]))

def tester (flip : Bool) (v : Nat) : Bool := if flip then v == 3 else v == 5

private theorem same_body (sign : Bool) : (prepare (exampleOf sign) 0 1).2 = shape := by
  cases sign <;> exact beq_iff_eq.mp (by decide +kernel)

private theorem same_out (sign : Bool) : sharedRows (exampleOf sign) 0 1 = [exterior sign] := by
  cases sign <;> exact beq_iff_eq.mp (by decide +kernel)

private theorem width (sign : Bool) : ∀ r ∈ exampleOf sign,r.length ≤ 3 := by
  have c : (exampleOf sign).all (fun r => decide (r.length ≤ 3)) = true := by cases sign <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp c r hr)

private theorem outside_sizes {r : Clause'} (thin : r.length ≤ 2) :
    ∃ v ∈ [2,3,4], v ∉ r.map Prod.fst := by
  by_contra no
  push Not at no
  have included : ([2,3,4] : List Nat).toFinset ⊆ (r.map Prod.fst).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (no v (List.mem_toFinset.mp hv))
  have cap := (Finset.card_le_card included).trans (List.toFinset_card_le _)
  have bound : 3 ≤ r.length := by simpa using cap
  omega

private theorem row_unchanged {r : Clause'} {v : Nat} (no : v ∉ r.map Prod.fst) (a : Nat → Bool) (b : Bool) :
    r.eval (Function.update a v b) = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  have unchanged (l : Literal Nat) (used : l ∈ r) : Function.update a v b l.1 = a l.1 := by
    have away : l.1 ≠ v := by
      intro h
      have before : l.1 ∈ r.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) used
      exact no (h ▸ before)
    exact Function.update_of_ne away b a
  exact ⟨fun ⟨l,hl,yes⟩ => ⟨l,hl,(unchanged l hl).symm.trans yes⟩,
    fun ⟨l,hl,yes⟩ => ⟨l,hl,(unchanged l hl).trans yes⟩⟩

theorem all_binary_consequences_universal (sign : Bool) {frame : Rows}
    (thin : ∀ r ∈ frame,r.length ≤ 2)
    (entailed : ∀ a, (sharedRows (exampleOf sign) 0 1).eval a = true → frame.eval a = true)
    (a : Nat → Bool) : frame.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨v,hv,no⟩ := outside_sizes (thin r hr)
  let bit := if v = 2 then sign else true
  let changed := Function.update a v bit
  have row : (exterior sign).eval changed = true := by
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,bit),?_,by simp [changed]⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [bit,exterior]
  have ext : (sharedRows (exampleOf sign) 0 1).eval changed = true := by
    simpa [same_out sign,CNF.eval_cons] using row
  have seen := (CNF.eval_eq_true_iff ..).mp (entailed changed ext) r hr
  exact (row_unchanged no a bit).symm.trans seen

private theorem tester_has_phase (flip : Bool) : ∃ p q, (phase p q shape).eval (tester flip) = true := by
  cases flip
  · exact ⟨true,false,by decide +kernel⟩
  · exact ⟨false,false,by decide +kernel⟩

private theorem tester_no_selected (flip : Bool) :
    ¬ ∃ p, (phase p (signedValue p flip) shape).eval (tester flip) = true := by
  intro yes
  obtain ⟨p,holds⟩ := yes
  cases p <;> cases flip <;> exact Bool.false_ne_true holds

theorem every_binary_frame_refuses (sign flip : Bool) {frame : Rows}
    (thin : ∀ r ∈ frame,r.length ≤ 2)
    (entailed : ∀ a, (sharedRows (exampleOf sign) 0 1).eval a = true → frame.eval a = true) :
    canIdentify (frame,(prepare (exampleOf sign) 0 1).2) flip = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have limits (p q : Bool) (r : Clause')
      (used : r ∈ frame ++ phase p q (prepare (exampleOf sign) 0 1).2) : r.length ≤ 2 :=
    (List.mem_append.mp used).elim (thin r) (banks_binary (width sign) 0 1 p q r)
  have ready := (phase_cover_exact limits).mp yes (tester flip)
    (all_binary_consequences_universal sign thin entailed _) (by
      simpa only [same_body sign] using tester_has_phase flip)
  exact tester_no_selected flip (by simpa only [same_body sign] using ready)

theorem original_pivots_refused (sign : Bool) :
    WidthDescent.offer (exampleOf sign) 0 = none ∧ WidthDescent.offer (exampleOf sign) 1 = none := by
  cases sign <;> decide +kernel

theorem contextual_recovers_positive : certifies (exampleOf true) 0 1 false = true := by
  decide +kernel

theorem signed_control_cannot_merge :
    (∃ p q, (exampleOf false).eval (Function.update (Function.update (tester false) 1 q) 0 p) = true) ∧
      ¬ ∃ p, (identify (exampleOf false) 0 1 false).eval (Function.update (tester false) 0 p) = true := by
  refine ⟨⟨true,false,by decide +kernel⟩,?_⟩
  intro yes
  obtain ⟨p,holds⟩ := yes
  cases p <;> exact Bool.false_ne_true holds

theorem contextual_refuses_signed_control : certifies (exampleOf false) 0 1 false = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  exact signed_control_cannot_merge.2 ((certifies_projects (width false) (by decide) hit _).mpr signed_control_cannot_merge.1)

theorem jointly_safe : (∀ a,
    (∃ p, (identify splitExample 0 1 false).eval (Function.update a 0 p) = true) ↔
      ∃ p q, splitExample.eval (Function.update (Function.update a 1 q) 0 p) = true) := by
  intro a
  apply identify_projects_of_cover (by decide) _ a
  have outside : sharedRows splitExample 0 1 = joint := beq_iff_eq.mp (by decide +kernel)
  have table : (prepare splitExample 0 1).2 = shape := beq_iff_eq.mp (by decide +kernel)
  intro b model _
  rw [outside] at model
  have leftExact : left.eval b = true ↔ b 2 = true ∨ b 3 = true := by
    simp [left,Clause.eval,Literal.eval]
  have rightExact : right.eval b = true ↔ b 2 = true ∨ b 4 = true := by
    simp [right,Clause.eval,Literal.eval]
  have join : (b 2 = true ∨ b 3 = true ∨ b 6 = true) ∧
      (b 2 = true ∨ b 4 = true ∨ b 6 = false) := by
    simpa [joint,CNF.eval_cons,Clause.eval,Literal.eval,Bool.or_eq_true_iff,or_assoc] using model
  have useful : left.eval b = true ∨ right.eval b = true := by
    rw [leftExact,rightExact]
    by_cases k : b 6 = true
    · have no : b 6 ≠ false := by simp [k]
      tauto
    · tauto
  rw [table]
  rcases useful with yes | yes
  · exact ⟨false,by simpa [shape,phase,signedValue,CNF.eval_cons] using yes⟩
  · exact ⟨true,by simpa [shape,phase,signedValue,CNF.eval_cons] using yes⟩

theorem single_row_scan_refuses_joint : certifies splitExample 0 1 false = false := by
  decide +kernel

#print axioms all_binary_consequences_universal
#print axioms every_binary_frame_refuses
#print axioms original_pivots_refused
#print axioms contextual_recovers_positive
#print axioms signed_control_cannot_merge
#print axioms contextual_refuses_signed_control
#print axioms jointly_safe
#print axioms single_row_scan_refuses_joint

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual.Controls
