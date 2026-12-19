import ResidualFanoOverlapComponentNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Controls

open Cslib.Logic.PL
open Projection (packet equations)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def leftSite : Site := ((4,5,6),7,1,2,3)
def middleSite : Site := ((5,6,7),8,11,12,13)
def rightSite : Site := ((6,7,8),9,21,22,23)

def sitesOfChain : List Site := [leftSite,middleSite,rightSite]
def pins : CNF Nat := [[(1,false)],[(21,true)]]
def chain : CNF Nat := packetBank sitesOfChain ++ pins

theorem ends_have_no_direct_key :
    (overlapKeys leftSite).all (fun key => !(overlapKeys rightSite).contains key) = true := by
  decide +kernel

theorem ends_join_through_middle :
    Batch.representative (network sitesOfChain) 1 = Batch.representative (network sitesOfChain) 21 := by
  apply (Batch.representative_exact _ _ _).mpr
  have first : Merge.Walk (network sitesOfChain) (anchor leftSite) (anchor middleSite) :=
    shared_key_walk (key := (5,6,7)) (by simp [sitesOfChain]) (by simp [sitesOfChain])
      (by decide +kernel) (by decide +kernel)
  have second : Merge.Walk (network sitesOfChain) (anchor middleSite) (anchor rightSite) :=
    shared_key_walk (key := (6,7,8)) (by simp [sitesOfChain]) (by simp [sitesOfChain])
      (by decide +kernel) (by decide +kernel)
  exact first.trans second

theorem chain_catalog : catalog chain = sitesOfChain := by decide +kernel

theorem one_seed_leaves_wide_row : (Overlap.prepare chain).any (fun r => r.length == 3) = true := by
  have step : Overlap.discover chain = some [((5,6,7),4,3,2,1),middleSite] := by decide +kernel
  rw [Overlap.prepare,step]
  decide +kernel

def reducedChain : CNF Nat :=
  pins ++ equations leftSite ++ link 1 11 ++ equations middleSite ++ link 1 21 ++ equations rightSite

theorem chain_reduced : prepare chain = reducedChain := by
  rw [prepare,chain_catalog]
  decide +kernel

theorem chain_size : chain.length = 38 ∧ (prepare chain).length = 18 ∧
    ∀ r ∈ prepare chain,r.length ≤ 2 := by
  rw [chain_reduced]
  decide +kernel

theorem chain_decided : solve chain = some false := by
  rw [solve_binary chain_size.2.2,chain_reduced]
  decide +kernel

def separateSite : Site := ((4,5,9),8,11,12,13)
def attachedSite : Site := ((4,5,9),8,11,2,13)

theorem cross_class_shared_stays :
    let ss := [leftSite,separateSite]
    let h := hiddenByClass (([],ss),exposures (locate ss))
    4 ∉ h ∧ 5 ∉ h := by decide +kernel

theorem shared_port_allows_erasure :
    let ss := [leftSite,attachedSite]
    let h := hiddenByClass (([],ss),exposures (locate ss))
    4 ∈ h ∧ 5 ∈ h := by decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Controls
