import ResidualQuarticUnitResolution

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 400000

theorem learned_covered {f g : CNF Nat} (small : ∀ r ∈ g,r.length ≤ 3)
    (explained : ∀ r ∈ g,Covered f r) : ∀ r ∈ unitLearned g,Covered f r := by
  intro r hr
  obtain ⟨e,used,rfl⟩ := List.mem_map.mp hr
  exact unit_cut_covered small explained (List.mem_filter.mp used).2

theorem learned_width (g : CNF Nat) : ∀ r ∈ unitLearned g,r.length = 2 := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

def feedback (g : CNF Nat) : CNF Nat := g ++ unitLearned g

theorem feedback_eval (g : CNF Nat) (a : Nat → Bool) : (feedback g).eval a = g.eval a := by
  rw [Bool.eq_iff_iff,feedback,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,unitLearned_entails h⟩⟩

def rounds (f : CNF Nat) : Nat → CNF Nat
  | 0 => f
  | k+1 => feedback (rounds f k)

theorem rounds_invariant {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) (k : Nat) :
    (∀ r ∈ rounds f k,r.length ≤ 3) ∧ (∀ r ∈ rounds f k,Covered f r) := by
  induction k with
  | zero =>
    refine ⟨small,fun r hr => ⟨r,.input hr ((List.toFinset_card_le r).trans (by have h := small r hr; omega)),
      List.Subset.refl _⟩⟩
  | succ k ih =>
    obtain ⟨wide,covered⟩ := ih
    constructor
    · intro r hr
      exact (List.mem_append.mp hr).elim (wide r) (fun new => (learned_width _ r new).trans_le (by decide))
    · intro r hr
      exact (List.mem_append.mp hr).elim (covered r) (learned_covered wide covered r)

theorem rounds_eval (f : CNF Nat) (k : Nat) (a : Nat → Bool) : (rounds f k).eval a = f.eval a := by
  induction k with
  | zero => rfl
  | succ k ih => exact (feedback_eval (rounds f k) a).trans ih

attribute [local irreducible] unitReject unitFrame unitLearned in
theorem unit_reject_covered {f g : CNF Nat} (small : ∀ r ∈ g,r.length ≤ 3)
    (explained : ∀ r ∈ g,Covered f r) (rejected : unitReject g = true) : Covered f [] := by
  apply binary_refutation_covered (g := unitFrame g) (guard := []) (by decide) (unitFrame_width g) _
    ((unitReject_iff _).mp rejected)
  intro r hr
  rw [unitFrame] at hr
  exact (List.mem_append.mp hr).elim (fun old => explained r (List.mem_filter.mp old).1)
    (learned_covered small explained r)

theorem refutation_of_round_reject {f : CNF Nat} {k : Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (rejected : unitReject (rounds f k) = true) : f.RefutableInWidth 4 := by
  obtain ⟨wide,covered⟩ := rounds_invariant small k
  obtain ⟨c,proof,empty⟩ := unit_reject_covered wide covered rejected
  have nil : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hl => List.not_mem_nil (empty hl)
  exact WidthFour.isProof (nil ▸ proof)

theorem no_round_reject {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (needsMore : ¬ f.RefutableInWidth 4) (k : Nat) : unitReject (rounds f k) = false :=
  Bool.eq_false_of_not_eq_true fun hit => needsMore (refutation_of_round_reject small hit)

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution
