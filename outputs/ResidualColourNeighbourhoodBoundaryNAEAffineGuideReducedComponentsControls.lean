import ResidualColourNeighbourhoodBoundaryNAEAffineGuideReducedComponentsNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ReducedComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open PhaseJoin.AffineRows.PivotReduction (MixClosed mix)

set_option maxRecDepth 28500
set_option maxHeartbeats 45000000

private def east : Row := [(2,true),(3,true),(4,true)]
private def west : Row := [(6,true),(7,true),(8,true)]
private def free : Row := [(10,true),(11,true),(12,true)]
private def core : Formula := [east,west,free]
private def redundant : RankSearch.Eqn := ⟨[2,3,4,10,11,12],false⟩
private def mixed : Board := (⟨[2,6],false⟩ :: redundant :: chart core,core)

private def cutEast (v : Nat) : Bool := ([2,3,4] : List Nat).contains v
private def zero (_ : Nat) : Bool := false
private def selected (v : Nat) : Bool := ([2,3,6,7,10,11] : List Nat).contains v

theorem removes_only_spurious_merge :
    (ResidualProduct.groups mixed.2).length = 3 ∧
    (CoupledComponents.components (visible mixed)).length = 1 ∧
    (components mixed).length = 2 ∧
    (let sizes := (CoupledComponents.bundle (board mixed)).map (fun b => b.2.length)
     sizes.count 1 = 1 ∧ sizes.count 2 = 1) ∧
    CoupledComponents.certified 1 mixed = false ∧
    certified 1 mixed = true ∧ BoardSat mixed := by
  have yes : certified 1 mixed = true := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,yes,certified_sound yes⟩

theorem true_tie_forbids_raw_cut : ¬ MixClosed (visible mixed).1 cutEast := by
  have a : ∀ e ∈ (visible mixed).1, e.Holds zero := by decide +kernel
  have b : ∀ e ∈ (visible mixed).1, e.Holds selected := by decide +kernel
  have fails : ¬ (∀ e ∈ (visible mixed).1, e.Holds (mix cutEast zero selected)) := by decide +kernel
  exact fun closed => fails (closed zero selected a b)

private def mixedBasis : XORSAT.System := [⟨[2,6],false⟩,⟨[6],true⟩]
private def normalizedBasis := PhaseJoin.AffineRows.PivotReduction.reduce mixedBasis

/-- Even when neither input equation is redundant, the displayed support may overmerge. -/
theorem necessary_generators_can_overmerge :
    (∀ e ∈ mixedBasis,∃ a : Nat → Bool,AffineSystem.Holds (mixedBasis.erase e) a ∧ ¬ e.Holds a) ∧
    normalizedBasis.1 = [(6,⟨[6],true⟩),(2,⟨[2],true⟩)] := by
  refine ⟨?_,by decide +kernel⟩
  intro e used
  rcases (show e = ⟨[2,6],false⟩ ∨ e = ⟨[6],true⟩ from by simpa [mixedBasis] using used) with rfl | rfl
  · exact ⟨fun v => v == 6,(PhaseJoin.AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩
  · exact ⟨fun _ => false,(PhaseJoin.AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

private def contradictory : Board := (⟨[2,2],true⟩ :: chart core,core)

theorem pivot_free_contradiction :
    (⟨[],true⟩ : RankSearch.Eqn) ∈ (board contradictory).1 ∧
    certified 1 contradictory = false ∧ ¬ BoardSat contradictory := by
  have marked : (⟨[],true⟩ : RankSearch.Eqn) ∈ (board contradictory).1 := by decide +kernel
  refine ⟨marked,by decide +kernel,fun yes => ?_⟩
  obtain ⟨a,h⟩ := (board_sat contradictory).mpr yes
  have bad := h.1 _ marked
  simp [AffineEquation.Holds,Bool.zero_eq_false] at bad

#eval ((ResidualProduct.groups mixed.2).length,
  (CoupledComponents.components (visible mixed)).length,(components mixed).length,
  CoupledComponents.certified 1 mixed,certified 1 mixed,certified 1 contradictory)

#print axioms removes_only_spurious_merge
#print axioms true_tie_forbids_raw_cut
#print axioms necessary_generators_can_overmerge
#print axioms pivot_free_contradiction

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ReducedComponents
