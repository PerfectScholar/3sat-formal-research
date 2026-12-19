import ResidualSeedAutarkyCompactPairedScan
import ResidualSeedAutarkyCompactPairedCover
import ResidualSeedAutarkyCompactScanControls

namespace CanonicalResidual.SeedAutarky.Compact.Paired.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.SeedAutarky.Compact.Controls (unresolved)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts)

set_option maxRecDepth 42000
set_option maxHeartbeats 16000000

def singleRail (g : CNF Nat) : Bool :=
  g.distinctVars.any (fun n => GuardAnchorChain.covers (g,[(n,false)]))

theorem complementary_pair_recovers :
    (parts (frame unresolved)).length = 1 ∧ Components.found unresolved = [] ∧
    singleRail (frame unresolved) = false ∧ (found unresolved).toFinset = {0,1,2} := by
  decide +kernel

def parity : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,true)]]

theorem parity_located : (found parity).toFinset = {0,1,2} := by decide +kernel

theorem parity_erased : step parity = [] := by
  have hub : 0 ∈ (found parity).toFinset := by rw [parity_located]; decide
  unfold step
  apply List.filter_eq_nil_iff.mpr
  intro r kept keptAgain
  have orig := (SeedAutarky.step_sublist parity).subset kept
  have hit : ∃ b : Bool, (0,b) ∈ r := by
    simp only [parity,List.mem_cons,List.not_mem_nil,or_false] at orig
    rcases orig with rfl | rfl | rfl | rfl
    all_goals first | exact ⟨true,by decide⟩ | exact ⟨false,by decide⟩
  obtain ⟨b,hb⟩ := hit
  exact ((UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨kept,keptAgain⟩)).2 (0,b) hb) hub

def joined : CNF Nat := unresolved ++
  [[(3,true),(4,true),(5,true)],[(3,false),(4,false),(5,false)],[(2,true),(3,true)]]

theorem joined_declines :
    (parts (frame joined)).length = 1 ∧ plan (frame joined) = none ∧ found joined = [] := by
  decide +kernel

theorem joined_cut_boundary :
    (∀ v, approved (frame joined) v = false) ∧
    GuardAnchorChain.covers
      (frame joined,pins 0 (false,false) ++ pins 3 (false,false)) = true := by
  let g := frame joined
  have declined : plan g = none := joined_declines.2.1
  have wide : ClauseMinimum.narrow g = false := by
    apply Bool.eq_false_iff.mpr
    intro small
    simp [plan,small] at declined
  have no : pivot g = none := by
    cases h : pivot g with
    | none => rfl
    | some v => simp [plan,wide,h] at declined
  refine ⟨fun v => Bool.eq_false_iff.mpr (fun ok => ?_),by decide +kernel⟩
  have picked := pivot_exists_of_approved wide ok
  simp [no] at picked

theorem joined_nine_slices : (coverSlices (frame joined) [0,3]).length = 9 ∧
    (∀ h ∈ coverSlices (frame joined) [0,3], ClauseMinimum.narrow h = true) ∧
    ∀ c : Nat → Bool, (frame joined).eval c = true ↔
      ∃ h ∈ coverSlices (frame joined) [0,3], h.eval c = true := by
  have present : ∀ v ∈ ([0,3] : List Nat), mutex v ∈ frame joined := by
    intro v hv
    apply Components.frame_has_mutex
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> decide +kernel
  have covered : GuardAnchorChain.covers (frame joined,coverPins [0,3]) = true := by
    simpa only [coverPins,List.flatMap_cons,List.flatMap_nil,List.append_nil] using joined_cut_boundary.2
  exact ⟨coverSlices_length _ _,coverSlices_exact present covered⟩

#print axioms complementary_pair_recovers
#print axioms parity_located
#print axioms parity_erased
#print axioms joined_declines
#print axioms joined_cut_boundary
#print axioms joined_nine_slices

end CanonicalResidual.SeedAutarky.Compact.Paired.Controls
