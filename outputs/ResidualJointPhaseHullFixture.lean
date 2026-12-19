import ResidualJointPhaseHullPivot
import ResidualJointPhaseSelectionFixture

/-! Test the smaller exact projection and a disjunction outside the binary representation class. -/
namespace CanonicalResidual.JointPhaseHull

open Cslib.Logic.PL
open JointPhaseCover (Phases covers covers_spec)
open SemanticJointPivot (Binary)

private abbrev fixture := JointPhaseSelection.fixture
private def sample : PairProjection.Input := (fixture,(0,1))
private abbrev phases := JointPivot.pool sample
private def twoUnits : CNF Nat := [[(2,true)],[(3,true)]]

private theorem fixture_union (a : Nat → Bool) :
    (∃ f ∈ phases, f.eval a = true) ↔ a 2 = true ∧ a 3 = true := by
  have outside : PairProjection.outsideRows sample = [] := by decide
  have size := (JointPhaseSelection.select_sublist sample).length_le.trans (by rfl : phases.length ≤ 4)
  have emitted := JointPhaseSelection.fixture_residual a
  change (JointPhaseSelection.output sample).eval a = true ↔ _ at emitted
  rw [JointPhaseSelection.output,outside,List.nil_append,JointPivot.emit_clean_eval _ size a,
    JointPhaseSelection.select_eval] at emitted
  exact emitted

private theorem fixture_gate : SemanticJointPivot.allBinary phases = true := by decide

private theorem fixture_common (r : Clause Nat) :
    common phases r = true ↔ ∀ a : Nat → Bool, a 2 = true ∧ a 3 = true → r.eval a = true := by
  have wide : ∀ f ∈ phases, Binary f := fun f hf r hr => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp fixture_gate f hf) r hr)
  rw [common_spec wide]
  refine ⟨fun h a both => ?_,fun h f hf a model => h a ((fixture_union a).mp ⟨f,hf,model⟩)⟩
  obtain ⟨f,hf,model⟩ := (fixture_union a).mpr both
  exact h f hf a model

private theorem fixture_single (v : Nat) (s : Bool) :
    common phases [(v,s)] = true ↔ (v,s) = (2,true) ∨ (v,s) = (3,true) := by
  rw [fixture_common]
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,Prod.mk.injEq]
  constructor
  · intro yes
    have sign : s = true := by simpa using (yes (fun _ => true) ⟨rfl,rfl⟩).symm
    have name := yes (fun k => decide (k = 2 ∨ k = 3)) (by decide)
    have listed : v = 2 ∨ v = 3 := by simpa [sign] using name
    exact listed.elim (fun h => Or.inl ⟨h,sign⟩) (fun h => Or.inr ⟨h,sign⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) a both
    · exact both.1
    · exact both.2

private theorem fixture_units : units phases = twoUnits := by
  have empty : common phases [] = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true ((fixture_common []).mp h (fun _ => true) ⟨rfl,rfl⟩)
  let relevant (r : Clause Nat) := decide (r = [(2,true)] ∨ r = [(3,true)])
  have filters : (unaryRows (vocabulary phases)).filter (common phases) =
      (unaryRows (vocabulary phases)).filter relevant := by
    apply List.filter_congr
    intro r hr
    simp only [unaryRows,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl | ⟨⟨v,s⟩,_,rfl⟩
    · simpa [relevant] using empty
    · apply Bool.eq_iff_iff.mpr
      simpa [relevant] using fixture_single v s
  exact filters.trans (by decide)

theorem fixture_checked : checked phases = some twoUnits := by
  have cert : covers (units phases,phases) = true := by
    rw [fixture_units]
    apply (covers_spec _ _ (by rfl) ?_).mpr
    · intro a good
      apply (fixture_union a).mpr
      simpa [twoUnits,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using good
    · intro r hr
      simp [twoUnits] at hr
      rcases hr with rfl | rfl <;> decide
  simp only [checked,fixture_gate,ite_true,cert]
  rw [fixture_units]

theorem fixture_projection : JointPhaseHullPivot.eligible sample = true ∧
    JointPhaseHullPivot.output sample = twoUnits ∧ JointPhaseSelection.cost sample = 9 := by
  have old : JointPhaseSelection.cost sample = 9 := JointPhaseSelection.fixture_cost
  have within : twoUnits.length ≤ JointPhaseSelection.cost sample := by rw [old]; decide
  have compact : BinaryBasis.reduce twoUnits = twoUnits := by decide
  have chosen : JointPhaseHullPivot.choice sample = some twoUnits := by
    simp only [JointPhaseHullPivot.choice,fixture_checked,Option.elim_some,compact,ite_eq_left within]
  have outside : PairProjection.outsideRows sample = [] := by decide
  exact ⟨JointPhaseHullPivot.accepts_previous sample (JointPhaseSelection.fixture_advances.2.2.1),
    by rw [JointPhaseHullPivot.output,chosen,Option.elim_some,outside]; decide,old⟩

private def ternaryUnion : Phases := [[[(0,true)]],[[(1,true)]],[[(2,true)]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rejects_ternary_union : checked ternaryUnion = none := by decide

end CanonicalResidual.JointPhaseHull

#print axioms CanonicalResidual.JointPhaseHull.fixture_projection
#print axioms CanonicalResidual.JointPhaseHull.rejects_ternary_union
