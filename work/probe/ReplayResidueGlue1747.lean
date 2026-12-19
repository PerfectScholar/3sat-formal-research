import ModThreeResidueLocalGlueNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Replay

open Cslib.Logic.PL
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (Models columns)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 5100000
set_option maxRecDepth 20500

def overlap : List Cell := [⟨0,1,2,0⟩,⟨0,1,3,1⟩]

private theorem overlap_valid : Valid 4 overlap := by
  intro k hk
  have two : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
  rcases two with rfl | rfl <;> unfold Scoped <;> decide +kernel

theorem overlap_sat : (assemble 4 overlap).OneSatisfiable := by
  apply (assembled_exact overlap_valid).mpr
  refine ⟨fun i => i == 2,fun k hk => ?_⟩
  have two : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
  rcases two with rfl | rfl <;> decide +kernel

theorem overlap_nine_field_models :
    ∃ lift : (Fin 2 → F) → Nat → F,
      (∀ p,Models (triples (assemble 4 overlap)) (lift p) ∧ ∀ i < 4,lift p i = 0) ∧
      Function.Injective (fun p => (columns (triples (assemble 4 overlap))).map (lift p)) :=
  product_fiber overlap_valid (fun _ => 0)

def blocked : List Cell := [⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩]

private theorem blocked_valid : Valid 3 blocked := by
  intro k hk
  have three : k = 0 ∨ k = 1 ∨ k = 2 := by change k < 3 at hk; omega
  rcases three with rfl | rfl | rfl <;> unfold Scoped <;> decide +kernel

private theorem residues : ∀ x : F,x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel

theorem blocked_unsat : ¬(assemble 3 blocked).OneSatisfiable := by
  rw [assembled_exact blocked_valid]
  rintro ⟨a,m⟩
  have distinct := residues (bit (a 0) + bit (a 1) + bit (a 2))
  rcases distinct with z | o | t
  · exact m 0 (by decide) z
  · exact m 1 (by decide) o
  · exact m 2 (by decide) t

theorem blocked_twenty_seven_field_models :
    ∃ lift : (Fin 3 → F) → Nat → F,
      (∀ p,Models (triples (assemble 3 blocked)) (lift p) ∧ ∀ i < 3,lift p i = 0) ∧
      Function.Injective (fun p => (columns (triples (assemble 3 blocked))).map (lift p)) :=
  product_fiber blocked_valid (fun _ => 0)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Replay
