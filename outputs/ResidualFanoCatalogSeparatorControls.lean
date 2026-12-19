import ResidualFanoCatalogSeparator

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Phase.EqualPair.Recovery (recover_encoded)

set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

def candidate : Site := ((0,1,2),3,4,5,6)

def threeShared : Finset Nat := {2,3,4}
def twoPackets : List Site := [((0,1,5),6,4,2,3),((2,3,7),8,4,9,10)]
def blocks (ss : List Site) : List Rows := ss.map rowsAt
def input (ss : List Site) : CNF Nat := encodeRows (blocks ss).flatten

theorem from_index {ss : List Site}
    (fits : valid (index (blocks ss).flatten,candidate) = true) : candidate ∈ catalog (input ss) := by
  have wide : ∀ r ∈ (blocks ss).flatten,r.length = 3 := by
    intro r used
    obtain ⟨B,inBank,row⟩ := List.mem_flatten.mp used
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp inBank
    rw [Projection.ordered_rows] at row
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp row
    rfl
  have recovery : GlobalCut.recover (input ss) = (blocks ss).flatten :=
    recover_encoded [] _ (by simp) wide
  apply catalog_complete (by decide +kernel) (by decide +kernel)
  rwa [recovery]

theorem private_of_overlap {cut : Finset Nat} {bank : List Rows}
    (within : ∀ A ∈ bank, ∀ B ∈ bank, A ≠ B →
      ∀ x ∈ A.flatten, x ∈ B.flatten → x ∈ cut) :
    PrivateOff cut bank := by
  intro x A B free hA hB inA inB
  by_contra different
  exact free (within A hA B hB different x inA inB)

theorem three_names_allow_mixed_catalog :
    threeShared.card = 3 ∧ PrivateOff threeShared (blocks twoPackets) ∧
      candidate ∈ catalog (input twoPackets) ∧
      ∀ B ∈ blocks twoPackets,valid (index B,candidate) = false := by
  have separated : PrivateOff threeShared (blocks twoPackets) := by
    apply private_of_overlap
    decide +kernel
  exact ⟨by decide +kernel,separated,from_index (by decide +kernel),by decide +kernel⟩

private def oneLine (j : Nat) (t : Triple) : Site :=
  ((t.1,t.2.1,11+4*j),12+4*j,t.2.2,13+4*j,14+4*j)

def sixPackets : List Site :=
  [oneLine 0 (0,1,4),oneLine 1 (2,3,4),oneLine 2 (0,2,5),
    oneLine 3 (1,3,5),oneLine 4 (0,3,6),oneLine 5 (1,2,6)]

theorem pairwise_one_allows_mixed_catalog :
    (∀ A ∈ blocks sixPackets, ∀ B ∈ blocks sixPackets, A ≠ B →
      (A.flatten.toFinset ∩ B.flatten.toFinset).card ≤ 1) ∧
    candidate ∈ catalog (input sixPackets) ∧
    (∀ B ∈ blocks sixPackets,valid (index B,candidate) = false) ∧
    ¬ ∃ cut : Finset Nat, cut.card ≤ 2 ∧ PrivateOff cut (blocks sixPackets) := by
  have localNo : ∀ B ∈ blocks sixPackets,valid (index B,candidate) = false := by decide +kernel
  have found : candidate ∈ catalog (input sixPackets) := from_index (by decide +kernel)
  refine ⟨by decide +kernel,found,localNo,?_⟩
  rintro ⟨cut,small,separated⟩
  have shape : ∀ B ∈ blocks sixPackets,∀ r ∈ B,r.length = 3 ∧ r.Nodup := by decide +kernel
  have exactCatalog := raw_catalog_localizes (s := candidate) small separated shape
    (base := []) (fun _ h => (List.not_mem_nil h).elim)
  obtain ⟨_,_,B,hB,validB⟩ := exactCatalog.mp found
  rw [localNo B hB] at validB
  cases validB

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.Controls
