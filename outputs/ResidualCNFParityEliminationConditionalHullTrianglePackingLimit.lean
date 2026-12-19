import ResidualCNFParityEliminationConditionalHullTrianglePackingWitness

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open ConditionalHull.Controls (replace single_flip_certificate)

set_option maxHeartbeats 3050000
set_option maxRecDepth 10500

theorem all_true_binary : (labelFrame input).eval (fun _ => true) = true :=
  (frame_eval _).mpr fun _ _ _ => Or.inl rfl

theorem hull_unconstrained (a : Potential) : (hull state.2).Holds a := by
  apply single_flip_certificate (frame_width shape) all_true_binary
  intro v _ _
  apply (frame_eval _).mpr
  intro x y related
  by_cases hit : name x = v
  · have away : name y ≠ v := fun h => related.1 (name_injective (hit.trans h.symm))
    exact Or.inr (by simp [replace,away])
  · exact Or.inl (by simp [replace,hit])

private theorem remains_width {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) (n : Nat) :
    ∀ r ∈ (repeats n s).2,r.length ≤ 2 := by
  induction n generalizing s with
  | zero => exact width
  | succ n ih => exact ih (enrich_width width)

theorem zero_cap_after_rounds (n : Nat) :
    let s := repeats n state
    AffineRelativeBasis.solveGiven 0 s (hull s.2) = none := by
  let s := repeats n state
  have eq : Same state s := pair_sweep_fixed n
  have width : ∀ r ∈ s.2,r.length ≤ 2 := remains_width (frame_width shape) n
  have models (a : Potential) : state.2.eval a = true ↔ s.2.eval a = true := by
    rw [eq.frame a]
  have allowed (a : Potential) : (hull s.2).Holds a :=
    (hull_congr (frame_width shape) width eq.scope models a).mp (hull_unconstrained a)
  have zero : state.1.Holds (fun _ => false) :=
    (Fundamental.build_exact (supportEdges_nodup _) _).mpr ⟨fun _ => false,fun _ _ => rfl⟩
  have feasible : XORSAT.Satisfiable (s.1 ++ hull s.2) :=
    ⟨fun _ => false,(holds_append _ _ _).mpr ⟨eq.board ▸ zero,allowed _⟩⟩
  have violated : ¬ s.1.Holds (fun _ => true) := by
    intro all
    exact state_unsatisfiable ⟨fun _ => true,eq.board.symm ▸ all,all_true_binary⟩
  change AffineRelativeBasis.solveGiven 0 s (hull s.2) = none
  cases found : AffineRelativeBasis.solveGiven 0 s (hull s.2)
  · rfl
  · have ready : (AffineRelativeBasis.solveGiven 0 s (hull s.2)).isSome = true := by simp [found]
    rcases (AffineRelativeBasis.solveGiven_domain width).mp ready with rejected | ⟨chosen,size,presents⟩
    · exact (rejected feasible).elim
    · have empty : chosen = [] := by simpa using size
      subst chosen
      have must := (presents (fun _ => true) (allowed _)).mp (by simp [AffineSystem.Holds])
      exact (violated must).elim

theorem pair_entry_open : Pair.specialize 0 input = none := by
  rw [Pair.specialize,ite_eq_left ((shapeCheck_exact _).mpr shape)]
  exact zero_cap_after_rounds 1

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking
