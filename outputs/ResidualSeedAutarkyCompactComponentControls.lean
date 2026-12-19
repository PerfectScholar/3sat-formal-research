import ResidualSeedAutarkyCompactComponentScan
import ResidualSeedAutarkyCompactScanControls
import ResidualSeedAutarkyCompactPaidBridge

namespace CanonicalResidual.SeedAutarky.Compact.Components.Controls

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.SeedAutarky.Compact.Controls (repairable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts)

set_option maxRecDepth 50000
set_option maxHeartbeats 24000000

def bridge : Clause Nat := [(0,true),(4,true),(5,true)]

def payload : CNF Nat :=
  [[(4,true),(5,true),(6,true)],[(4,false),(5,false),(6,false)]]

def linked (paid : Bool) : CNF Nat :=
  repairable ++ payload ++ (if paid then [[(4,true),(5,true)]] else []) ++ [bridge]

theorem same_source_connectivity :
    (parts (linked true)).length = 1 ∧ (parts (linked false)).length = 1 := by decide +kernel

theorem paid_bridge_drops {l : Lit} (inside : l ∈ bridge) :
    ClauseMinimum.reduceRow (GuardImplicationTable.build (binaryFrame (linked true))) (demand bridge l) =
      none := by
  apply guarded_bridge_deleted
  · decide
  · decide
  · decide
  · decide
  · intro c model
    exact binary_guard (f := linked true) (x := (0,true)) (t := (3,false))
      (by decide) (by decide) (by decide) model
  · exact inside

theorem paid_old :
    Compact.scan (linked true) = none ∧ SeedAutarky.step (linked true) = repairable := by
  decide +kernel

theorem paid_locally_recognized :
    (parts (Compact.frame (linked true))).length = 2 ∧ (ready (linked true)).length = 1 ∧
      (found (linked true)).toFinset = {0,1,2,3} := by
  decide +kernel

theorem paid_clears : Components.step (linked true) = [] := by
  have hub : 0 ∈ found (linked true) :=
    List.mem_toFinset.mp (by rw [paid_locally_recognized.2.2]; decide)
  unfold Components.step
  rw [paid_old.2]
  apply List.filter_eq_nil_iff.mpr
  intro r used kept
  have inRow : ∃ b : Bool, (0,b) ∈ r := by
    simp only [repairable,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨true,by decide⟩ | exact ⟨false,by decide⟩
  obtain ⟨b,hb⟩ := inRow
  exact ((UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨used,kept⟩)).2 (0,b) hb)
    (List.mem_toFinset.mpr hub)

theorem unpaid_stays_connected :
    (parts (Compact.frame (linked false))).length = 1 ∧ found (linked false) = [] ∧
      Components.step (linked false) = linked false := by
  decide +kernel

#print axioms same_source_connectivity
#print axioms paid_bridge_drops
#print axioms paid_old
#print axioms paid_locally_recognized
#print axioms paid_clears
#print axioms unpaid_stays_connected

end CanonicalResidual.SeedAutarky.Compact.Components.Controls
