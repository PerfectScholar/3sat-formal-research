import ResidualColourPaletteBoundaryGateWitnessJointRefutationNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def lit (n : Nat) : Lit := (n,true)

def demands : CNF Nat := [[lit 0,lit 1,lit 2],[lit 3,lit 5,lit 6],[lit 4,lit 7,lit 8],
  [lit 5,lit 6,lit 9],[lit 7,lit 8,lit 10]]

def board (linked : Bool) : CNF Nat :=
  [[(1,false),(3,false)],[(2,false),(4,false)],[(0,false),(5,false)],[(1,false),(8,false)],
   [(3,false),(7,false)],[(6,false),(7,false)],[(6,false),(8,false)]] ++
     (if linked then [[(9,false),(10,false)]] else [])

def background (linked : Bool) : Background := (board linked,build (board linked))
def query (linked : Bool) : Background × CNF Nat := (background linked,demands)

def probe (linked : Bool) : Probe :=
  (background linked,outside demands (lit 0),lit 0,lit 3,lit 4)

def pins : RowPair := ([lit 3,lit 5,lit 6],[lit 4,lit 7,lit 8])

def expectedCut : TwoWay.Pair := (((lit 1,lit 0),[lit 3,lit 8]),((lit 2,lit 0),[lit 4]))

def firstRows : CNF Nat := [[lit 1,lit 2],[lit 3,lit 5,lit 6],[lit 4,lit 7,lit 8],
  [lit 5,lit 6,lit 9],[lit 7,lit 8,lit 10]]

def secondRows : CNF Nat := [[lit 1,lit 2],[lit 5],[lit 4,lit 7,lit 8],[lit 5],[lit 7,lit 8,lit 10]]

def finalRows : CNF Nat := [[lit 1,lit 2],[lit 5],[lit 7],[lit 5],[lit 7]]

theorem same_eligible_pair (linked : Bool) : Joint.pairs (problem (probe linked)) = [pins] := by
  cases linked <;> decide

theorem projected_units (linked : Bool) :
    Joint.residual ((attachedFrame (probe linked)).2,pins) = [[lit 9],[lit 10]] := by
  cases linked <;> decide +kernel

theorem relaxed_still_possible (linked : Bool) :
    mayNeedBoth ((probe linked).1.2,(probe linked).2) = true := by
  cases linked <;> decide +kernel

theorem linked_refutes : refutes (probe true) = true := by decide +kernel

theorem unlinked_joint : Joint.answer (problem (probe false)) = some true := by decide +kernel

theorem old_stage_fixed :
    PrivateBlockers.stage (background true).2 (prepare ((background true).2,demands),demands) = demands := by
  decide +kernel

theorem first_cut :
    choose (background true,demands,prepare ((background true).2,demands)) = some expectedCut := by
  apply beq_iff_eq.mp
  decide +kernel

private def firstBook : Book :=
  restrict (alphabet firstRows) (prepare ((background true).2,demands))

private def secondBook : Book := restrict (alphabet secondRows) firstBook

theorem first_stage :
    stage (background true) (prepare ((background true).2,demands),demands) = firstRows := by
  have fact : TwoWay.cut demands (lit 0) = firstRows := by decide
  simpa [stage,old_stage_fixed,first_cut,expectedCut] using fact

theorem second_stage :
    stage (background true) (firstBook,firstRows) = secondRows := by decide +kernel

theorem third_stage :
    stage (background true) (secondBook,secondRows) = finalRows := by decide +kernel

theorem linked_reaches_binary : execute (query true) = finalRows := by
  have initiallyWide : Closure.shortTest demands = false := by decide
  have firstWide : Closure.shortTest firstRows = false := by decide
  have secondWide : Closure.shortTest secondRows = false := by decide
  have small : Closure.shortTest finalRows = true := by decide
  have firstMoves : (firstRows == demands) = false := by decide
  have secondMoves : (secondRows == firstRows) = false := by decide
  have one : tick (background true) (initial (query true)) = ((firstRows,false),firstBook) := by
    have ini : initial (query true) = ((demands,false),prepare ((background true).2,demands)) := by
      simp [initial,query,start,Closure.initial,initiallyWide]
    rw [ini]
    simp only [tick,Bool.false_eq_true,ite_false,first_stage,firstMoves,firstWide,Bool.false_or,firstBook]
  have two : tick (background true) ((firstRows,false),firstBook) = ((secondRows,false),secondBook) := by
    simp only [tick,Bool.false_eq_true,ite_false,second_stage,secondMoves,secondWide,Bool.false_or,secondBook]
  have three : tick (background true) ((secondRows,false),secondBook) =
      ((finalRows,true),restrict (alphabet finalRows) secondBook) := by
    simp only [tick,Bool.false_eq_true,ite_false,third_stage,small,Bool.or_true]
  have rounds :
      ((tick (background true))^[3] (initial (query true))) =
        ((finalRows,true),restrict (alphabet finalRows) secondBook) := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_zero_apply,one,two,three]
  have halted : tick (background true) ((finalRows,true),restrict (alphabet finalRows) secondBook) =
      ((finalRows,true),restrict (alphabet finalRows) secondBook) := rfl
  have enough : 3 ≤ Closure.alphabetCount demands+2 := by decide
  have fuel : Closure.alphabetCount demands+2 = (Closure.alphabetCount demands+2-3)+3 := by omega
  unfold execute
  change (if Closure.shortTest demands = true then demands else
    ((tick (background true))^[Closure.alphabetCount demands+2] (initial (query true))).1.1) = finalRows
  simp only [initiallyWide,Bool.false_eq_true,ite_false]
  rw [fuel,Function.iterate_add_apply,rounds,Function.iterate_fixed halted]

theorem unlinked_stage_fixed :
    stage (background false) (prepare ((background false).2,demands),demands) = demands := by
  decide +kernel

def raw (linked : Bool) : CNF Nat := board linked ++ demands

def rawFrame (linked : Bool) : Latent.Frame :=
  Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare (raw linked))))

theorem prior_binary_declines : PrivateBlockers.tryClosure (rawFrame true) = none := by
  decide +kernel

theorem raw_binary_branch : (tryClosure (rawFrame true)).isSome = true := by decide +kernel

theorem raw_entry : run (raw true) = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp raw_binary_branch
  have open_ : (WitnessSplit.prepare (raw true)).1 = false := by decide +kernel
  have first : run (raw true) = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare (raw true))))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  have sat : (raw true).Satisfiable := ⟨fun v => v == 1 || v == 5 || v == 7,by decide⟩
  have yes := (run_exact first).mpr sat
  rwa [yes] at first

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Controls
