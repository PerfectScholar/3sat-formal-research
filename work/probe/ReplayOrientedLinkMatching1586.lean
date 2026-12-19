import ResidualOrientedLinkMatching
import ResidualAffineEmptyThreePadding
import ResidualOrientedLinkReductionControls

namespace CanonicalResidual.OrientedLinkBatch.Matching.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 4200000
set_option maxRecDepth 23000

private def sourceRows : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(2,true),(3,true),(1,false)]]

def raw : CNF Nat :=
  ((AffineEmptyThreeEncoding.Padding.build sourceRows).relabel (64 - ·)).reverse.map List.reverse

def trace (f : CNF Nat) :=
  let g := CompanionCollapse.collapse f
  (f.length,g.length,(proposed g).length,(selected g).length,(jobs g).length,
    (Reduction.prepare f).length,(prepare f).length,Reduction.binary (prepare f),run f)

theorem overlap_collapses :
    raw.length = 6 ∧ (CompanionCollapse.collapse raw).length = 4 ∧
    (proposed (CompanionCollapse.collapse raw)).length = 3 ∧
    selected (CompanionCollapse.collapse raw) = [] ∧
    (jobs (CompanionCollapse.collapse raw)).length = 2 ∧
    (Reduction.prepare raw).length = 4 ∧ (prepare raw).length = 1 ∧
    Reduction.binary (prepare raw) = true := by
  decide +kernel

theorem overlap_accepts : run raw = some true := by
  decide +kernel

private def p₀ : Clause Nat := [(0,true),(2,true),(4,true)]
private def p₁ : Clause Nat := [(1,true),(3,true),(5,true)]
private def n₀ : Clause Nat := [(4,false),(1,false)]
private def n₁ : Clause Nat := [(5,false),(0,false)]
private def cycle : CNF Nat := [p₀,p₁,n₀,n₁]
private def originalLinks : List Job := [(4,p₀,n₀),(5,p₁,n₁)]
private def exchangedLinks : List Job := [(0,p₀,n₁),(1,p₁,n₀)]

/-- Two maximum batches on an alternating cycle can project to different variable sets. -/
theorem cycle_has_distinct_projections :
    (proposed cycle).length = 4 ∧ (jobs cycle).length = 2 ∧
    (proposed cycle).contains (4,p₀,n₀) = true ∧
    (proposed cycle).contains (5,p₁,n₁) = true ∧
    (proposed cycle).contains (0,p₀,n₁) = true ∧
    (proposed cycle).contains (1,p₁,n₀) = true ∧
    (applyJobs cycle originalLinks).distinctVars.contains 0 = true ∧
    (applyJobs cycle exchangedLinks).distinctVars.contains 0 = false := by
  decide +kernel

#eval trace raw
#eval trace Reduction.Controls.shuffled

end CanonicalResidual.OrientedLinkBatch.Matching.Controls
