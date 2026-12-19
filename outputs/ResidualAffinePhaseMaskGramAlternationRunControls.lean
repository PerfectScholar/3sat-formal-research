import ResidualAffinePhaseMaskGramAlternationRunNative
import ResidualAffinePhaseMaskGramAlternationControls

/-! Compare two routes at one cap and isolate an obstruction caused solely
by the order in which exact clauses are processed. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.StreamControls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open Difference.Controls (query clauses weightOne weight_one_has_no_alternation)

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def pinRow : Row := [(2,false)]

def pinBoard : Equations := [⟨[2],false⟩]

def blocked : Equations := [⟨[2],false⟩,⟨[0],true⟩,⟨[1],true⟩]

def pinFirst : Query := ([],pinRow :: weightOne)

def pinLast : Query := ([],weightOne ++ [pinRow])

theorem same_complete_condition (a : Assignment) :
    pinFirst.2.eval a = pinLast.2.eval a := by
  simp [pinFirst,pinLast,CNF.eval_append,CNF.eval_cons,Bool.and_comm]

theorem pin_first_prefixes : PrefixRepresentable pinFirst := by
  intro cs pre hasClause
  have len : cs.length ≤ 4 := pre.length_le
  have pos : cs.length ≠ 0 := fun e => hasClause (List.length_eq_zero_iff.mp e)
  have split := List.prefix_iff_eq_take.mp pre
  by_cases single : cs.length = 1
  · refine ⟨[pinBoard],?_⟩
    rw [split,single]
    intro a
    cases h : a 2 <;> simp [pinFirst,pinRow,pinBoard,alternates,AffineSystem.Holds,
      AffineEquation.Holds,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
  · have casesLen : cs.length = 2 ∨ cs.length = 3 ∨ cs.length = 4 := by omega
    refine ⟨[pinBoard,blocked],?_⟩
    rcases casesLen with len2 | len3 | len4
    all_goals first | rw [split,len2] | rw [split,len3] | rw [split,len4]
    all_goals
      intro a
      cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
        simp [pinFirst,pinRow,pinBoard,blocked,weightOne,alternates,AffineSystem.Holds,
          AffineEquation.Holds,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z]

theorem pin_first_decides : ∃ b, decideQuery pinFirst = some b :=
  (decideQuery_iff pinFirst).mpr pin_first_prefixes

theorem pin_last_refuses_every_cap (cap : Nat) : bounded cap pinLast = none := by
  cases h : bounded cap pinLast with
  | none => rfl
  | some out =>
    have pre : weightOne <+: pinLast.2 := ⟨[pinRow],rfl⟩
    obtain ⟨xs,rep⟩ := bounded_requires_prefixes h weightOne pre (by simp [weightOne])
    apply (weight_one_has_no_alternation xs ?_).elim
    intro a
    exact (rep a).trans (run_nonzero [] weightOne a).symm

-- The incumbent accepts the first clause at this cap, then declines the full query.
#guard ((Difference.bounded 1200 ((query false).1,(query false).2.take 1)).map
  fun ts => (encTable ts).length) == some 802
#guard (Difference.bounded 1200 (query false)).isNone
#guard ((bounded 1200 (query false)).map fun ts => (encTable ts).length) == some 1145
#guard decideBounded 1200 (query false) == some true

-- The same strict extension also occurs with no equations in the input frame.
#guard (Difference.bounded 750 ([],clauses false)).isNone
#guard decideBounded 750 ([],clauses false) == some true
#guard decideQuery pinFirst == some true
#guard (decideQuery pinLast).isNone
#guard decideQuery ([],[[(0,true)],[(0,false)]]) == some false

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.StreamControls
