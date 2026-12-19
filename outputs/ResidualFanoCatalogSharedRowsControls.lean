import ResidualFanoCatalogSharedRowsNative
import ResidualFanoCatalogSeparatorControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Separator.Controls (candidate blocks input twoPackets sixPackets from_index private_of_overlap)

set_option maxHeartbeats 2450000
set_option maxRecDepth 7500

def threeNames : List Nat := [2,3,4]
def sixPacketNames : List Nat := [0,1,2,3,4,5,6]

theorem three_names_one_shared_row :
    (∃ x ∈ Projection.inside candidate, x ∉ threeNames.toFinset) ∧
    (∀ B ∈ blocks twoPackets,valid (index B,candidate) = false) ∧
    shared threeNames.toFinset (blocks twoPackets).flatten = [[4,2,3]] ∧
    check ((threeNames,blocks twoPackets),candidate) = true := by
  decide +kernel

theorem six_packets_candidate_all_shared :
    (∀ x ∈ Projection.inside candidate, x ∈ sixPacketNames.toFinset) ∧
    (∀ B ∈ blocks sixPackets,valid (index B,candidate) = false) ∧
    valid (index (shared sixPacketNames.toFinset (blocks sixPackets).flatten),candidate) = true ∧
    check ((sixPacketNames,blocks sixPackets),candidate) = true := by
  decide +kernel

def fourNames : List Nat := [0,1,2,3]
def privatePortPackets : List Site :=
  [((0,1,2),3,4,7,8),((0,1,2),3,9,5,10),((0,1,2),3,11,12,6)]

theorem all_interiors_shared_can_require_multiple_private_blocks :
    PrivateOff fourNames.toFinset (blocks privatePortPackets) ∧
    (∀ x ∈ Projection.inside candidate, x ∈ fourNames.toFinset) ∧
    shared fourNames.toFinset (blocks privatePortPackets).flatten = [] ∧
    candidate ∈ catalog (input privatePortPackets) ∧
    check ((fourNames,blocks privatePortPackets),candidate) = false := by
  have separate : PrivateOff fourNames.toFinset (blocks privatePortPackets) := by
    apply private_of_overlap
    decide +kernel
  exact ⟨separate,by decide +kernel,by decide +kernel,from_index (by decide +kernel),by decide +kernel⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows.Controls
