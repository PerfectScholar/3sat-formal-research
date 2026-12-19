import ResidualFanoOverlapCapacityNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity.Controls

open Cslib.Logic.PL
open Projection (packet equations triangles)

set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

def first : Site := ((4,5,6),7,1,2,3)
def second : Site := ((4,5,8),9,11,13,12)
def sites : List Site := [first,second]
def pins : CNF Nat := [[(1,false)],[(11,true)]]
def closedPair : CNF Nat := packetBank sites ++ pins
def binaryPair : CNF Nat := pins ++ equations first ++ equations second

def reservedGate (q : CNF Nat × List Site) : Bool :=
  let roster := (locate q.2).zipIdx
  canHide (roster,candidates ((Overlap.exterior q,q.2),roster))

theorem pair_kept_by_classes :
    let roster := locate sites
    let hidden := hiddenByClass ((pins,sites),exposures roster)
    4 ∉ hidden ∧ 5 ∉ hidden := by decide +kernel

theorem pair_capacity : reservedGate (closedPair,sites) = true := by decide +kernel

theorem pair_only_two_requests :
    let roster := (locate sites).zipIdx
    let hidden := candidates ((pins,sites),roster)
    requests (roster,hidden) = [4,5] := by decide +kernel

private theorem pair_catalog : catalog closedPair = sites := by decide +kernel

theorem pair_reduced : prepare closedPair = binaryPair := by
  rw [prepare,pair_catalog]
  have gate := pair_capacity
  unfold reservedGate at gate
  rw [compile]
  dsimp only
  rw [ite_eq_left gate]
  decide +kernel

theorem pair_sizes : closedPair.length = 26 ∧ (prepare closedPair).length = 10 := by
  rw [pair_reduced]
  decide +kernel

theorem pair_decided : solve closedPair = some true := by
  rw [solve,pair_reduced]
  decide +kernel

def saturatedPins : CNF Nat := pins ++ [[(6,false)],[(9,true)]]
def saturated : CNF Nat := packetBank sites ++ saturatedPins

theorem saturated_rejects_reservations : reservedGate (saturated,sites) = false := by
  decide +kernel

theorem saturated_unsat : ¬ saturated.Satisfiable := by
  rintro ⟨a,model⟩
  rw [saturated,CNF.eval_append,Bool.and_eq_true,packetBank,CNF.eval_flatMap_eq_true_iff] at model
  obtain ⟨packs,pinned⟩ := model
  have given : a 1 = false ∧ a 11 = true ∧ a 6 = false ∧ a 9 = true := by
    simpa [saturatedPins,pins,CNF.eval_cons,Clause.eval_cons,Literal.eval] using pinned
  have left := ((packet_pairs first a).mp (packs first (by simp [sites]))).2 (2,4,6) (by decide +kernel)
  have right := ((packet_pairs second a).mp (packs second (by simp [sites]))).2 (12,4,9) (by decide +kernel)
  change a 4 ≠ a 1 ∨ a 6 ≠ a 1 at left
  change a 4 ≠ a 11 ∨ a 9 ≠ a 11 at right
  rw [given.1,given.2.2.1] at left
  rw [given.2.1,given.2.2.2] at right
  have cannotFalse := left.resolve_right (not_not.mpr rfl)
  have cannotTrue := right.resolve_right (not_not.mpr rfl)
  cases value : a 4
  · exact cannotFalse value
  · exact cannotTrue value

def eraseWithoutReserves (q : CNF Nat × List Site) : CNF Nat :=
  let outside := Overlap.exterior q
  let entries := locate q.2
  outside ++ fragments (entries,candidates ((outside,q.2),entries.zipIdx))

theorem ignoring_reserves_changes_answer :
    (eraseWithoutReserves (saturated,sites)).Satisfiable ∧ ¬ saturated.Satisfiable :=
  ⟨⟨fun x => ([9,11,12,13] : List Nat).contains x,by decide +kernel⟩,saturated_unsat⟩

def visibleOpposite : CNF Nat := packetBank sites ++ pins ++ [[(6,true)],[(9,false)]]

theorem visible_opposite_still_declines :
    reservedGate (visibleOpposite,sites) = false ∧ visibleOpposite.Satisfiable :=
  ⟨by decide +kernel,⟨fun x => ([4,6,7,11,12,13] : List Nat).contains x,by decide +kernel⟩⟩

def commonPacket : Site := ((4,8,9),10,11,2,13)
def exceptionalPacket : Site := ((4,14,15),16,21,22,23)
def threeSites : List Site := [first,commonPacket,exceptionalPacket]
def threePackets : CNF Nat := packetBank threeSites ++ [[(1,false)],[(21,true)]]

theorem one_exception_covers_three :
    hosts ((locate threeSites).zipIdx,4) = [(0,1),(1,1),(2,21)] ∧
    reservedGate (threePackets,threeSites) = true := by decide +kernel

theorem three_unlinked_decline : eligible [(0,1),(1,11),(2,21)] = false := by decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity.Controls
