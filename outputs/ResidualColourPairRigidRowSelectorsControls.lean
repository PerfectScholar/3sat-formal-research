import ResidualColourPairRigidRowSelectorsNative
import ResidualColourPairRigidRowValuesControls

/-! Changing the last parity reverses the result at two former unresolved fixed points. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

private def corner (x y : Bool) : Choices := ([⟨[0],x⟩],[⟨[1],y⟩])

private def fixture (required : Bool) : ChoicesList :=
  ([⟨[0],true⟩],[⟨[0,1],required⟩]) :: [corner false false,corner false true,corner true false]

theorem fixed_points_before :
    RowValues.solveBoard (fixture true) = none ∧ RowValues.solveBoard (fixture false) = none :=
  ⟨RowValues.Controls.trap_unresolved.2,by decide +kernel⟩

theorem rank_answers (required : Bool) :
    let s := compile (close (fixture required))
    AffineBinaryAbsorption.solveBinary s = none ∧
      AffineFrameRankOne.rankSolve s = some (!required) := by
  cases required <;> constructor <;> decide +kernel

theorem conflicting_fixed_point :
    primary (close (fixture true)) = some false ∧ solveBoard (fixture true) = some false := by
  have before : Contextual.decideState (close (fixture true)) = none := RowValues.Controls.trap_unresolved.1
  have answer : primary (close (fixture true)) = some false := by
    simpa [primary,before,AffineFrameRankOne.solveState,(rank_answers true).1] using (rank_answers true).2
  exact ⟨answer,by simp [solveBoard,solveState,answer]⟩

theorem consistent_fixed_point :
    primary (close (fixture false)) = some true ∧ solveBoard (fixture false) = some true := by
  have before : Contextual.decideState (close (fixture false)) = none := by decide +kernel
  have answer : primary (close (fixture false)) = some true := by
    simpa [primary,before,AffineFrameRankOne.solveState,(rank_answers false).1] using (rank_answers false).2
  exact ⟨answer,by simp [solveBoard,solveState,answer]⟩

private def site (x y : Nat) : ChoicesList :=
  [([⟨[x],true⟩],[⟨[y],true⟩]),([⟨[y],true⟩],[⟨[x,y],true⟩])]

private def twoSites : ChoicesList := site 0 1 ++ site 2 3

theorem two_independent_sites_escape :
    solveBoard twoSites = none ∧ ∃ a,Models twoSites a := by
  refine ⟨by decide +kernel,fun _ => true,?_⟩
  intro q h
  simp only [twoSites,site,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [HoldsEither,AffineSystem.Holds,AffineEquation.Holds]

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves RowValues.Controls.cyclic_entry_regression.1,
    attempt_preserves RowValues.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Controls
