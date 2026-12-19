import ResidualSeedAutarkyCompactSingleRailScan
import ResidualSeedAutarkyCompactRailAliasControls

namespace CanonicalResidual.SeedAutarky.Compact.SingleRail.Controls

open Cslib.Logic.PL
open AutarkyWidth (rail)
open RailAlias (admits ready reduced)
open Paired.RegionalProjection.Release.Controls (tied)
open ConditionalHornPairs.Regional (partition)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open TwoTerminal (localRows)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 54000
set_option maxHeartbeats 40000000

/-- Two independent systems force 0 and 1 false. Every source name has both signs. -/
def forcedCopies : CNF Nat :=
  [[(0,false)],[(0,true),(2,true)],[(2,false),(3,true)],[(3,false),(2,true)],
   [(1,false)],[(1,true),(4,true)],[(4,false),(5,true)],[(5,false),(4,true)]]

theorem forced_copy_sizes :
    (SeedAutarky.Compact.frame forcedCopies).numVars = 12 ∧
    (reduced (SeedAutarky.Compact.frame forcedCopies) (RailAlias.prepare forcedCopies).2).numVars = 8 ∧
    (reduced (SeedAutarky.Compact.frame forcedCopies) (prepare forcedCopies).2).numVars = 5 := by
  decide +kernel

theorem forced_copy_single_class :
    RailAlias.rename (prepare forcedCopies).2 (rail (0,true)) =
      RailAlias.rename (prepare forcedCopies).2 (rail (1,true)) ∧
    RailAlias.rename (prepare forcedCopies).2 (rail (0,false)) ≠
      RailAlias.rename (prepare forcedCopies).2 (rail (1,false)) := by
  decide +kernel

theorem forced_copy_ready : admits (prepare forcedCopies) = true ∧ ready (prepare forcedCopies) = true := by
  decide +kernel

private def forcedModel (v : Nat) : Bool := ([2,3,4,5] : List Nat).contains v

theorem forced_clears_early : quotientStep forcedCopies = [] ∧ step forcedCopies = [] := by
  have model : forcedCopies.eval forcedModel = true := by decide +kernel
  have clear := (quotient_clears_iff forced_copy_ready.1 forced_copy_ready.2).mpr ⟨forcedModel,model⟩
  exact ⟨clear,by unfold step; change (if (quotientStep forcedCopies).isEmpty then quotientStep forcedCopies else _) = _; rw [clear]; rfl⟩

/-- The paired pass skips this input, while the independent pass runs on its coarser quotient. -/
theorem independent_units_admitted :
    let f : CNF Nat := [[(0,false)],[(1,false)]]
    admits (RailAlias.prepare f) = false ∧ admits (prepare f) = true ∧ ready (prepare f) = true := by
  decide +kernel

theorem tied_has_same_size :
    (reduced (SeedAutarky.Compact.frame tied) (prepare tied).2).numVars = 6 := by
  decide +kernel

/-- A clause system with both signs at every name and no paired contraction. -/
def branching : CNF Nat :=
  [[(0,false)],[(1,false)],
   [(0,true),(2,true),(3,true)],[(1,true),(2,true),(3,true)],
   [(2,false),(4,true)],[(3,false),(4,true)],[(4,false),(2,true),(3,true)]]

private def quotientParts := partition (reduced (prepare branching).1 (prepare branching).2)
private def region : List Nat := [3,6,8,5,10]
private def body := localRows quotientParts.2 region

theorem branching_contraction :
    admits (RailAlias.prepare branching) = false ∧ admits (prepare branching) = true ∧
    (SeedAutarky.Compact.frame branching).numVars = 10 ∧
    (reduced (prepare branching).1 (prepare branching).2).numVars = 8 := by
  decide +kernel

/-- The old paired cut is unavailable even though one quotient bit gives two exact binary slices. -/
theorem branching_cut_gap :
    region ∈ sourceRegions quotientParts.2 ∧ Paired.CoverSearch.plan 1 body = none ∧
    ClauseMinimum.narrow (GuardAnchorChain.condition (body,[(6,false)])) = true ∧
    ClauseMinimum.narrow (GuardAnchorChain.condition (body,[(6,true)])) = true := by
  decide +kernel

#print axioms forced_copy_sizes
#print axioms forced_copy_single_class
#print axioms forced_copy_ready
#print axioms forced_clears_early
#print axioms independent_units_admitted
#print axioms tied_has_same_size
#print axioms branching_contraction
#print axioms branching_cut_gap

end CanonicalResidual.SeedAutarky.Compact.SingleRail.Controls
