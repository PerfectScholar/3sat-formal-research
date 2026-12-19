
import ResidualSemanticSupportChoiceLearningNative
import Mathlib.Order.WellFounded

namespace CanonicalResidual.Coverage.BoundaryPeel

open Cslib.Logic.PL SemanticSupport

abbrev Rank := Nat × Nat

def rank (f : CNF Nat) : Rank := (f.numVars,f.length)

def Smaller (f g : CNF Nat) : Prop := Prod.Lex (· < ·) (· < ·) (rank f) (rank g)

theorem smaller_wf : WellFounded Smaller :=
  InvImage.wf rank ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem exists_minimal (P : CNF Nat → Prop) (nonempty : ∃ f, P f) :
    ∃ f, P f ∧ ∀ g, Smaller g f → ¬ P g := by
  obtain ⟨f,h⟩ := nonempty
  induction f using smaller_wf.induction with
  | h f ih =>
    by_cases down : ∃ g, Smaller g f ∧ P g
    · obtain ⟨g,less,has⟩ := down
      exact ih g less has
    · exact ⟨f,h,fun g less has => down ⟨g,less,has⟩⟩

theorem normalized_names (g : CNF Nat) : (ChoiceLearning.prepareThree 1 g).vars ⊆ g.vars := by
  unfold ChoiceLearning.prepareThree
  split
  · exact (ChoiceLearning.iterate_bound 1 (SignedLearning.fuel g) g).1.names
  · simp [CNF.vars]

/-- Strict loss of a name is enough regardless of how many short rows get learned. -/
theorem normalized_smaller {f g : CNF Nat} {v : Nat}
    (sub : g.vars.toFinset ⊆ f.vars.toFinset.erase v) (live : v ∈ f.vars) :
    Smaller (ChoiceLearning.prepareThree 1 g) f := by
  apply Prod.Lex.left
  change (ChoiceLearning.prepareThree 1 g).numVars < f.numVars
  have keep : (ChoiceLearning.prepareThree 1 g).vars.toFinset ⊆ g.vars.toFinset := by
    intro u hu
    exact List.mem_toFinset.mpr (normalized_names g (List.mem_toFinset.mp hu))
  have lt : (f.vars.toFinset.erase v).card < f.vars.toFinset.card :=
    Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr live)
  have size := (Finset.card_le_card (keep.trans sub)).trans_lt lt
  have card (a : CNF Nat) : a.vars.toFinset.card = a.numVars := by
    have eq : a.distinctVars.toFinset = a.vars.toFinset := by
      ext x
      simp [CNF.mem_distinctVars]
    rw [← eq, List.toFinset_card_of_nodup (CNF.nodup_distinctVars a),CNF.length_distinctVars]
  simpa only [card] using size

theorem pin_smaller (f : CNF Nat) (v : Nat) (b : Bool) (live : v ∈ f.vars) :
    Smaller (ChoiceLearning.prepareThree 1 (f.restrict v b)) f :=
  normalized_smaller CNF.vars_restrict_subset live

def OnBoundary (f : CNF Nat) (B : List Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v ∈ B, b v = a v) ∧ f.eval b = true

theorem append_on_boundary {f g : CNF Nat} {B : List Nat} {a : Nat → Bool}
    (separates : ∀ v ∈ f.vars, v ∈ g.vars → v ∈ B) :
    OnBoundary (f ++ g) B a ↔ OnBoundary f B a ∧ OnBoundary g B a := by
  constructor
  · rintro ⟨w,fit,model⟩
    have both := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    exact ⟨⟨w,fit,both.1⟩,⟨w,fit,both.2⟩⟩
  · rintro ⟨⟨x,xFit,xModel⟩,⟨y,yFit,yModel⟩⟩
    let w (v : Nat) := if v ∈ f.vars ∨ v ∈ B then x v else y v
    have first : f.eval w = true := (CNF.eval_congr (fun v hv =>
      ite_eq_left (Or.inl hv))).trans xModel
    have second : g.eval w = true := (CNF.eval_congr (fun v hv => by
      by_cases keep : v ∈ f.vars ∨ v ∈ B
      · have bound := keep.elim (fun h => separates v h hv) id
        exact (ite_eq_left keep).trans ((xFit v bound).trans (yFit v bound).symm)
      · exact ite_eq_right keep)).trans yModel
    refine ⟨w,fun v hv => (ite_eq_left (Or.inr hv)).trans (xFit v hv),?_⟩
    rw [CNF.eval_append,first,second]
    rfl

/-- A block whose every boundary assignment extends can be peeled semantically. -/
theorem peel_exact {f g : CNF Nat} {B : List Nat}
    (separates : ∀ v ∈ f.vars, v ∈ g.vars → v ∈ B)
    (free : ∀ a, OnBoundary g B a) : (f ++ g : CNF Nat).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans h)).1⟩
  · rintro ⟨a,h⟩
    obtain ⟨w,_,model⟩ := (append_on_boundary separates).mpr ⟨⟨a,fun _ _ => rfl,h⟩,free a⟩
    exact ⟨w,model⟩

end CanonicalResidual.Coverage.BoundaryPeel


