import ResidualJointPhaseSelection

/-! A phase covered by two incomparable phases defeats every one-to-one comparison. -/
namespace CanonicalResidual.JointPhaseSelection

open Cslib.Logic.PL
open JointPhaseCover (Phases)
open SemanticJointPivot (phaseProduct Binary)

def fixture : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(1,true),(4,true)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(3,true)],[(0,true),(1,false),(4,false)],
   [(0,false),(1,true),(2,true)],[(0,false),(1,true),(3,true)],[(0,false),(1,true),(5,true)],
   [(0,false),(1,false),(2,true)],[(0,false),(1,false),(3,true)],[(0,false),(1,false),(5,true)]]

private def aPhase : CNF Nat := [[(2,true)],[(3,true)],[(4,true)]]
private def bPhase : CNF Nat := [[(2,true)],[(3,true)],[(4,false)]]
private def cPhase : CNF Nat := [[(2,true)],[(3,true)],[(5,true)]]

private theorem phases : JointPivot.pool (fixture,(0,1)) = [aPhase,bPhase,cPhase,cPhase] := by decide

private theorem ab_eval (a : Nat → Bool) :
    (∃ f ∈ [aPhase,bPhase], f.eval a = true) ↔ a 2 = true ∧ a 3 = true := by
  cases h : a 4 <;>
    simp [aPhase,bPhase,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

private theorem pool_eval (a : Nat → Bool) :
    (∃ f ∈ JointPivot.pool (fixture,(0,1)), f.eval a = true) ↔ a 2 = true ∧ a 3 = true := by
  constructor
  · rintro ⟨f,hf,ok⟩
    simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp [aPhase,bPhase,cPhase,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval, Bool.and_eq_true] at ok
    all_goals exact ⟨ok.1,ok.2.1⟩
  · intro bits
    obtain ⟨f,hf,yes⟩ := (ab_eval a).mpr bits
    exact ⟨f,by simpa [phases] using (List.sublist_append_left [aPhase,bPhase] [cPhase,cPhase]).subset hf,yes⟩

private def aModel (v : Nat) : Bool := (v == 2) || (v == 3) || (v == 4)
private def bModel (v : Nat) : Bool := (v == 2) || (v == 3)

private theorem needs_a : aPhase ∈ select (fixture,(0,1)) := by
  obtain ⟨f,hf,yes⟩ := (select_eval (fixture,(0,1)) aModel).mpr ((pool_eval aModel).mpr (by decide))
  have member := (select_sublist (fixture,(0,1))).subset hf
  have unique : (JointPivot.pool (fixture,(0,1))).all
      (fun g => !(g.eval aModel) || g == aPhase) = true := by decide
  have same := List.all_eq_true.mp unique f member
  simp [yes] at same
  exact same ▸ hf

private theorem needs_b : bPhase ∈ select (fixture,(0,1)) := by
  obtain ⟨f,hf,yes⟩ := (select_eval (fixture,(0,1)) bModel).mpr ((pool_eval bModel).mpr (by decide))
  have member := (select_sublist (fixture,(0,1))).subset hf
  have unique : (JointPivot.pool (fixture,(0,1))).all
      (fun g => !(g.eval bModel) || g == bPhase) = true := by decide
  have same := List.all_eq_true.mp unique f member
  simp [yes] at same
  exact same ▸ hf

private theorem both_cost (gs : Phases) (many : 2 ≤ gs.length) (sizes : ∀ f ∈ gs, f.length = 3) :
    9 ≤ phaseProduct gs := by
  rcases gs with _ | ⟨f,_ | ⟨g,rest⟩⟩
  · simp at many
  · simp at many
  · have fl := sizes f (by simp)
    have gl := sizes g (by simp)
    rcases rest with _ | ⟨u,_ | ⟨w,rest⟩⟩
    · simp [phaseProduct,JointPivot.slot,fl,gl]
    · have ul := sizes u (by simp)
      simp [phaseProduct,JointPivot.slot,fl,gl,ul]
    · have ul := sizes u (by simp)
      have wl := sizes w (by simp)
      simp [phaseProduct,JointPivot.slot,fl,gl,ul,wl]

theorem fixture_cost : cost (fixture,(0,1)) = 9 := by
  have sub : ([aPhase,bPhase] : Phases).Sublist (JointPivot.pool (fixture,(0,1))) := by
    rw [phases]
    exact List.sublist_append_left [aPhase,bPhase] [cPhase,cPhase]
  have wide : ∀ f ∈ JointPivot.pool (fixture,(0,1)), Binary f :=
    fun f hf r hr => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (by decide : SemanticJointPivot.allBinary (JointPivot.pool (fixture,(0,1))) = true) f hf) r hr)
  have upper := cost_minimal_binary (fixture,(0,1)) wide sub (fun a => (ab_eval a).trans (pool_eval a).symm)
  have lower : 9 ≤ cost (fixture,(0,1)) := by
    apply both_cost
    · have apart : aPhase ≠ bPhase := by decide
      have within : ({aPhase,bPhase} : Finset (CNF Nat)) ⊆ (select (fixture,(0,1))).toFinset := by
        intro f hf
        simp only [Finset.mem_insert,Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact List.mem_toFinset.mpr needs_a
        · exact List.mem_toFinset.mpr needs_b
      have counts := (Finset.card_le_card within).trans (List.toFinset_card_le _)
      simpa [apart] using counts
    · intro f hf
      have member := (select_sublist (fixture,(0,1))).subset hf
      simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
  exact Nat.le_antisymm upper lower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem previous_cost : SemanticJointPivot.summaryCount (fixture,(0,1)) = 27 := by decide

theorem fixture_advances : fixture.length = 12 ∧
    SemanticJointPivot.eligible (fixture,(0,1)) = false ∧ eligible (fixture,(0,1)) = true ∧
    (output (fixture,(0,1))).length = 9 := by
  have inside : (PairProjection.localRows (fixture,(0,1))).length = 12 := by decide
  have outside : PairProjection.outsideRows (fixture,(0,1)) = [] := by decide
  refine ⟨rfl,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    have h : SemanticJointPivot.summaryCount (fixture,(0,1)) ≤
        (PairProjection.localRows (fixture,(0,1))).length := of_decide_eq_true yes
    rw [previous_cost,inside] at h
    omega
  · apply decide_eq_true
    rw [fixture_cost,inside]
    decide
  · rw [output_length,fixture_cost,outside]
    rfl

theorem fixture_residual (a : Nat → Bool) : (output (fixture,(0,1))).eval a = true ↔ a 2 = true ∧ a 3 = true := by
  have outside : PairProjection.outsideRows (fixture,(0,1)) = [] := by decide
  have small := (select_sublist (fixture,(0,1))).length_le.trans (by decide : (JointPivot.pool (fixture,(0,1))).length ≤ 4)
  rw [output,outside,List.nil_append,JointPivot.emit_clean_eval _ small a,select_eval,pool_eval]

end CanonicalResidual.JointPhaseSelection

#print axioms CanonicalResidual.JointPhaseSelection.fixture_advances
#print axioms CanonicalResidual.JointPhaseSelection.fixture_residual
