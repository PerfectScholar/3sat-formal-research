import ResidualBinaryHeadBundlesRun

namespace CanonicalResidual.BinaryHeadBundles.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open BinaryOneHotShortening (one)

set_option maxRecDepth 19500
set_option maxHeartbeats 5800000

def sharedHead : Head := ((0,true),(1,true))
def nextHead : Head := ((4,true),(5,true))
def tails : List Lit := [(2,true),(3,true)]
def nextTails : List Lit := [(0,false),(1,false)]
def breaks : Rows := [[(2,false),(3,false)]]
def agrees : Rows := [[(2,false),(3,true)]]

def specimen : Rows := breaks ++ group sharedHead tails
def cascade : Rows := specimen ++ group nextHead nextTails

theorem conflict_without_complementary_tail_names :
    BinaryOneHotShortening.sweep specimen = specimen ∧
      sweep specimen = breaks ++ [clause sharedHead,clause sharedHead] ∧
      run cascade = breaks ++ [clause sharedHead,clause sharedHead,clause nextHead,clause nextHead] ∧
      sweep cascade = breaks ++ [clause sharedHead,clause sharedHead] ++ group nextHead nextTails := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel),
    beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

theorem flipped_background_has_no_exact_binary_bundle :
    viable (build agrees) sharedHead tails = true ∧
      run (agrees ++ group sharedHead tails) = agrees ++ group sharedHead tails ∧
      ¬ Projected agrees sharedHead tails := by
  have trueGuard : viable (build agrees) sharedHead tails = true := by decide +kernel
  refine ⟨trueGuard,beq_iff_eq.mp (by decide +kernel),?_⟩
  have narrow (r : Row) (hr : r ∈ agrees) : r.length ≤ 2 := by
    obtain rfl := List.mem_singleton.mp hr
    exact le_rfl
  intro possible
  rcases (projected_exact narrow sharedHead tails).mp possible with conflict | short
  · exact Bool.false_ne_true (conflict.symm.trans trueGuard)
  · have accept := short (2,true) (by decide)
    have blocked : blockedSides (build agrees) sharedHead (2,true) = false := by decide +kernel
    exact Bool.false_ne_true (blocked.symm.trans accept)

def crossing : Rows :=
  [[(0,true),(1,true),(2,true)],[(0,true),(2,false),(3,true)],[(1,true),(2,false),(3,false)]]

theorem cross_head_consequence_survives_as_an_unlearned_binary_clause :
    run crossing = crossing ∧
      (∀ a : Nat → Bool,crossing.eval a = true → (clause sharedHead).eval a = true) := by
  refine ⟨beq_iff_eq.mp (by decide +kernel),?_⟩
  intro a good
  cases h : a 0 <;> cases j : a 1 <;> cases k : a 2 <;> cases m : a 3 <;>
    simp_all [crossing,sharedHead,clause,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

#print axioms conflict_without_complementary_tail_names
#print axioms flipped_background_has_no_exact_binary_bundle
#print axioms cross_head_consequence_survives_as_an_unlearned_binary_clause

end CanonicalResidual.BinaryHeadBundles.Controls
