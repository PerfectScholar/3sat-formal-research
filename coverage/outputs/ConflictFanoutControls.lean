
import ConflictFanoutCap
import BicliqueAutoControls

namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL SemanticSupport ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit

def k33Input : Input := labeled (compiled (named K33.graph))

theorem k33_is_routed : input (ChoiceLearning.prepareThree 1 K33.formula) = k33Input := by
  rw [K33.normalized_id,input,K33.literal_graph]
  rfl

theorem k33_rows : k33Input.1.1.length = 87 := by decide +native

private theorem no14 : within k33Input 14 = false := by decide +native

private theorem yes15 : within k33Input 15 = true := by decide +native

theorem k33_threshold (cap : Nat) : within k33Input cap = true ↔ 15 ≤ cap := by
  constructor
  · intro on
    by_contra small
    have h : within k33Input 14 = true := (HallProbe.within_hall _ _).mpr (fun s =>
      ((HallProbe.within_hall _ _).mp on s).trans (by omega))
    rw [no14] at h
    contradiction
  · intro h
    exact (HallProbe.within_hall _ _).mpr (fun s =>
      ((HallProbe.within_hall _ _).mp yes15 s).trans (by exact_mod_cast h))

theorem k33_no_at_biclique_cap : query 3 K33.formula = none := by
  cases e : query 3 K33.formula with
  | none => rfl
  | some b =>
    have got := (query_returns_iff K33.formula 3).mp ⟨b,e⟩
    dsimp only at got
    rcases got with blocked | fit
    · rw [K33.normalized_id,DirectRecognition.base_blocked_iff] at blocked
      have cleared : (ProjectionWidth.BinaryAffine.binaryCore K33.formula).Satisfiable := by
        refine ⟨fun _ => false,?_⟩
        rw [K33.core_eq]
        decide +kernel
      exact (blocked cleared).elim
    · have h := (k33_threshold 3).mp (k33_is_routed ▸ fit)
      omega

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.k33_threshold
