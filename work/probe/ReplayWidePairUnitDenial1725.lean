import ResidualWidePairUnitDenialNative

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial.Replay

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (denial)
open MatchingFrame.StallPadding (rows)

set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

def center : Clause Nat := [(0,true),(2,true),(3,true)]
def source : CNF Nat :=
  [center,[(1,true),(2,false),(4,true)],[(3,false),(5,true),(6,true)],center] ++ rows 8

def across : Clause Nat := [(0,true),(1,true)]
def within : Clause Nat := [(0,true),(2,true)]

theorem across_still_skips : declineCheck (source,across) = true :=
  retains_old_decline (by decide +kernel)

theorem within_duplicate_units :
    sourceUnits (source.restrictList (denial within)) = [(3,true),(3,true)] := by
  decide +kernel

theorem within_one_binary : base (prepare (source,within)).2 = [[(5,true),(6,true)]] := by
  decide +kernel

theorem within_newly_skips :
    QuietBlocks.declineCheck (source,within) = false ∧ declineCheck (source,within) = true := by
  decide +kernel

theorem within_abstains : inspect (ConditionalCapacity.residual source within) = none :=
  declineCheck_sound within_newly_skips.2

def cyclic : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(3,true),(4,true)],[(2,false),(3,false),(5,true)]] ++ rows 8

def cyclicQuery : Clause Nat := [(0,true),(1,true)]

theorem cyclic_frame_overlaps :
    ¬ MatchingFrame.Shape (base (ConditionalCapacity.residual cyclic cyclicQuery)) := by
  intro shape
  have frame : base (ConditionalCapacity.residual cyclic cyclicQuery) =
      [[(3,true),(4,true)],[(3,false),(5,true)]] := by decide +kernel
  rw [frame] at shape
  have clash := shape.separate [(3,true),(4,true)] (by simp) [(3,false),(5,true)] (by simp) (by decide)
  exact Finset.disjoint_left.mp clash (show 3 ∈ support [(3,true),(4,true)] by decide)
    (show 3 ∈ support [(3,false),(5,true)] by decide)

theorem cyclic_does_not_skip : declineCheck (cyclic,cyclicQuery) = false := by decide +kernel

#eval do
  let inputs := [(source,across),(source,within),(cyclic,cyclicQuery)]
  let before := inputs.map QuietBlocks.declineCheck
  let after := inputs.map declineCheck
  if before != [true,false,false] || after != [true,true,false] then
    throw (IO.userError s!"Unexpected two-pin decisions: {repr (before,after)}")
  IO.println "Old and new guard flags for unit-free, duplicate-unit, and cyclic controls:"
  IO.println (reprStr (before,after))

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial.Replay

