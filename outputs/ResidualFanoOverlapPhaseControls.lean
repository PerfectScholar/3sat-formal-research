import ResidualFanoOverlapPhaseNative
import ResidualFanoOverlapCapacityControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Capacity.Controls (first second saturatedPins saturated visibleOpposite)

set_option maxHeartbeats 15000000
set_option maxRecDepth 24000

def visiblePins : CNF Nat := Capacity.Controls.pins ++ [[(6,true)],[(9,false)]]
abbrev pairSites : List Site := Capacity.Controls.sites

def pairedBinary (outer : CNF Nat) : CNF Nat :=
  frame (outer,locate pairSites) ++ binaryBody (first,false) ++ binaryBody (second,true)

private theorem saturated_catalog : catalog saturated = pairSites := by decide +kernel
private theorem visible_catalog : catalog visibleOpposite = pairSites := by decide +kernel

theorem saturated_binary : prepare saturated = pairedBinary saturatedPins := by
  rw [prepare,saturated_catalog]
  have out : exterior (saturated,pairSites) = saturatedPins := by decide +kernel
  rw [out]
  decide +kernel

theorem visible_binary : prepare visibleOpposite = pairedBinary visiblePins := by
  rw [prepare,visible_catalog]
  have out : exterior (visibleOpposite,pairSites) = visiblePins := by decide +kernel
  rw [out]
  decide +kernel

theorem same_structure_counts : saturated.length = 28 ∧ visibleOpposite.length = 28 ∧
    (prepare saturated).length = 24 ∧ (prepare visibleOpposite).length = 24 ∧
    (∀ r ∈ prepare saturated,r.length ≤ 2) ∧ (∀ r ∈ prepare visibleOpposite,r.length ≤ 2) := by
  rw [saturated_binary,visible_binary]
  decide +kernel

theorem opposite_decisions : solve saturated = some false ∧ solve visibleOpposite = some true := by
  rw [solve_binary (f := saturated) same_structure_counts.2.2.2.2.1,
    solve_binary (f := visibleOpposite) same_structure_counts.2.2.2.2.2,
    saturated_binary,visible_binary]
  decide +kernel

def secondOnFirstSide : Site := ((4,8,9),10,11,2,13)
def firstOnSecondSide : Site := ((4,14,15),16,21,22,23)
def secondOnSecondSide : Site := ((4,24,25),26,31,22,33)
def fourSites : List Site := [first,secondOnFirstSide,firstOnSecondSide,secondOnSecondSide]
def pinsAtNonRepresentatives : CNF Nat := [[(3,false)],[(33,true)]]

theorem two_charges_either_way_fails_one_reserve :
    Capacity.hosts ((locate fourSites).zipIdx,4) = [(0,1),(1,1),(2,21),(3,21)] ∧
    Capacity.eligible (Capacity.hosts ((locate fourSites).zipIdx,4)) = false := by decide +kernel

private def fourFrame : CNF Nat := frame (pinsAtNonRepresentatives,locate fourSites)

theorem opposite_fixed_through_ports :
    fixed (GuardImplicationTable.build (HornHull.binaryPart fourFrame),1) = some false ∧
    fixed (GuardImplicationTable.build (HornHull.binaryPart fourFrame),21) = some true := by
  decide +kernel

theorem multiple_charge_binary : ∀ c ∈ substitute (pinsAtNonRepresentatives,locate fourSites),c.length ≤ 2 := by
  apply substitute_binary
  · decide +kernel
  · intro p hp
    have representatives : ((locate fourSites).map Prod.snd).all (fun v => v == 1 || v == 21) = true :=
      by decide +kernel
    have choose := List.all_eq_true.mp representatives p.2 (List.mem_map_of_mem hp)
    change (fixed (GuardImplicationTable.build (HornHull.binaryPart fourFrame),p.2)).isSome = true
    rcases Bool.or_eq_true_iff.mp choose with left | right
    · rw [beq_iff_eq.mp left,opposite_fixed_through_ports.1]
      rfl
    · rw [beq_iff_eq.mp right,opposite_fixed_through_ports.2]
      rfl

theorem free_anchor_stays_unfixed :
    fixed (GuardImplicationTable.build (HornHull.binaryPart (frame ([],locate pairSites))),1) = none := by
  decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Controls
