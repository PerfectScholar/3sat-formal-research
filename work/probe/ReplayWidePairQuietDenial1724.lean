import ResidualWidePairQuietDenialGuard
import ResidualWidePairSingletonStallPadding

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit letters)
open OneRowAbsorption (seed_model_iff)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open MatchingFrame.StallPadding (rows)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def source : CNF Nat :=
  [[(0,true),(2,true),(3,true)],[(1,true),(2,false),(4,true)]] ++ rows 8

def across : Clause Nat := [(0,true),(1,true)]
def within : Clause Nat := [(0,true),(2,true)]

theorem across_frame :
    base (source.restrictList (denial across)) = [[(2,true),(3,true)],[(2,false),(4,true)]] := by
  decide +kernel

theorem across_abstains : inspect (ConditionalCapacity.residual source across) = none :=
  declineCheck_sound (p := (source,across)) (by decide +kernel)

theorem within_keeps_unit :
    sourceUnits (source.restrictList (denial within)) = [(3,true)] ∧ declineCheck (source,within) = false := by
  decide +kernel

def threeClauses : CNF Nat :=
  [[(0,false),(1,false)],[(1,false),(2,false)],[(2,false),(0,false)],
   [(0,true),(3,true),(4,true)],[(1,true),(5,true),(6,true)],[(2,true),(7,true),(8,true)]]

private theorem not_both {x y : Nat}
    (used : [(x,false),(y,false)] ∈ base threeClauses) :
    ((x,true),(y,true)) ∉ (prepare threeClauses).2.2 := by
  intro edge
  obtain ⟨_,_,a,model,ax,ay⟩ := seed_model_iff.mp edge
  have falsifies := (CNF.eval_eq_true_iff ..).mp model [(x,false),(y,false)] used
  change a x = true at ax
  change a y = true at ay
  simp [Clause.eval_cons,ax,ay] at falsifies

theorem three_clauses_can_make_triangle :
    ¬ TriangleFree (prepare threeClauses).2.2 (wideRows threeClauses) := by
  intro sparse
  let x : Lit := (0,true)
  let y : Lit := (1,true)
  let z : Lit := (2,true)
  have xy : compat (prepare threeClauses).2.2 (0,x) (0,y) = false :=
    Bool.eq_false_iff.mpr fun good => not_both (by decide +kernel) ((seed_compat_iff x y 0 0).mp good)
  have xz : compat (prepare threeClauses).2.2 (0,x) (0,z) = false :=
    Bool.eq_false_iff.mpr fun good => not_both (x := 2) (y := 0) (by decide +kernel)
      ((seed_compat_iff z x 0 0).mp ((compat_symm _ _ _).trans good))
  have yz : compat (prepare threeClauses).2.2 (0,y) (0,z) = false :=
    Bool.eq_false_iff.mpr fun good => not_both (by decide +kernel) ((seed_compat_iff y z 0 0).mp good)
  have must := sparse x (by decide +kernel) y (by decide +kernel) z (by decide +kernel) xy xz
  exact Bool.false_ne_true (yz.symm.trans must)

#eval do
  let keys := [across,within]
  let flags := keys.map fun q => declineCheck (source,q)
  let options := keys.map fun q => inspectDenial (source,q)
  if flags != [true,false] || options != [none,none] then
    throw (IO.userError s!"Unexpected quiet denial comparison: {repr (flags,options)}")
  IO.println "The overlapping-pair residual is skipped. The unit-bearing residual uses ordinary capacity."

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.Replay

