import ResidualColourPaletteBoundaryGateWitnessSynchronizedExchangeNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

def lit (n : Nat) : Lit := (n,true)

def linkedRows : CNF Nat := [[lit 0,lit 1,lit 2],[lit 3,lit 4,lit 5]]

def linkedBase : CNF Nat :=
  [[(0,false),(4,false)],[(0,false),(5,false)],[(1,false),(3,false)],
   [(1,false),(5,false)],[(2,false),(3,false)],[(2,false),(4,false)]]

def linkedQuery : Background × CNF Nat := ((linkedBase,build linkedBase),linkedRows)

theorem synchronous_old_model :
    ∃ a,(linkedBase ++ linkedRows).eval a = true ∧ a 0 = true ∧ a 3 = true :=
  ⟨fun n => n == 0 || n == 3,by decide⟩

theorem synchronous_new_model :
    ∃ a,(linkedBase ++ linkedRows).eval a = true ∧ a 1 = true ∧ a 4 = true :=
  ⟨fun n => n == 1 || n == 4,by decide⟩

theorem synchronous_old_fixed :
    Refutation.stage linkedQuery.1 (prepare (linkedQuery.1.2,linkedRows),linkedRows) = linkedRows := by
  decide +kernel

theorem synchronous_yz_share_blocker :
    blocked (build linkedBase) (lit 1,lit 0) (lit 3) = true ∧
      blocked (build linkedBase) (lit 2,lit 0) (lit 3) = true := by decide +kernel

theorem synchronous_shrinks : execute linkedQuery = [[lit 1,lit 2],[lit 4,lit 5]] := by
  decide +kernel

def rows : CNF Nat := linkedRows ++ [[lit 6,lit 7,lit 8]]

def board (extra : Bool) : CNF Nat := linkedBase ++
  [[(0,false),(6,false)],[(2,false),(8,false)],[(3,false),(7,false)],[(3,false),(8,false)],
   [(4,false),(6,false)],[(4,false),(7,false)],[(5,false),(6,false)]] ++
  (if extra then [[(1,false),(7,false)]] else [])

def background (extra : Bool) : Background := (board extra,build (board extra))

def query (extra : Bool) : Background × CNF Nat := (background extra,rows)

def firstMove : Move := (((lit 1,lit 0),[lit 3]),((lit 4,lit 3),[lit 0,lit 6]))
def secondMove : Move := (((lit 4,lit 3),[lit 6]),((lit 8,lit 6),[lit 2,lit 3]))

def firstRows : CNF Nat := [[lit 1,lit 2],[lit 3,lit 4,lit 5],[lit 6,lit 7,lit 8]]
def secondRows : CNF Nat := [[lit 1,lit 2],[lit 4,lit 5],[lit 6,lit 7,lit 8]]
def finalRows : CNF Nat := [[lit 1,lit 2],[lit 4,lit 5],[lit 7,lit 8]]

private def startBook : Book := prepare ((background false).2,rows)
private def firstBook : Book := restrict (alphabet firstRows) startBook
private def secondBook : Book := restrict (alphabet secondRows) firstBook

theorem first_previous_fixed : Refutation.stage (background false) (startBook,rows) = rows := by
  decide +kernel

theorem first_exchange : choose ((background false).2,startBook) = some firstMove := by
  apply beq_iff_eq.mp
  decide +kernel

theorem first_stage : stage (background false) (startBook,rows) = firstRows := by
  have fact : TwoWay.cut rows (lit 0) = firstRows := by decide
  simpa [stage,first_previous_fixed,first_exchange,firstMove] using fact

theorem second_previous_fixed : Refutation.stage (background false) (firstBook,firstRows) = firstRows := by
  decide +kernel

theorem second_exchange : choose ((background false).2,firstBook) = some secondMove := by
  apply beq_iff_eq.mp
  decide +kernel

theorem second_stage : stage (background false) (firstBook,firstRows) = secondRows := by
  have fact : TwoWay.cut firstRows (lit 3) = secondRows := by decide
  simpa [stage,second_previous_fixed,second_exchange,secondMove] using fact

theorem third_ordinary : Refutation.stage (background false) (secondBook,secondRows) = finalRows := by
  decide +kernel

theorem third_stage : stage (background false) (secondBook,secondRows) = finalRows := by
  have moves : finalRows ≠ secondRows := by decide
  simp [stage,third_ordinary,moves]

theorem reaches_binary : execute (query false) = finalRows := by
  have initiallyWide : Closure.shortTest rows = false := by decide
  have firstWide : Closure.shortTest firstRows = false := by decide
  have secondWide : Closure.shortTest secondRows = false := by decide
  have small : Closure.shortTest finalRows = true := by decide
  have firstMoves : (firstRows == rows) = false := by decide
  have secondMoves : (secondRows == firstRows) = false := by decide
  have one : tick (background false) (Refutation.initial (query false)) = ((firstRows,false),firstBook) := by
    have ini : Refutation.initial (query false) = ((rows,false),startBook) := by
      simp [Refutation.initial,query,start,Closure.initial,initiallyWide,startBook]
    rw [ini]
    simp only [tick,Bool.false_eq_true,ite_false,first_stage,firstMoves,firstWide,Bool.false_or,firstBook]
  have two : tick (background false) ((firstRows,false),firstBook) = ((secondRows,false),secondBook) := by
    simp only [tick,Bool.false_eq_true,ite_false,second_stage,secondMoves,secondWide,Bool.false_or,secondBook]
  have three : tick (background false) ((secondRows,false),secondBook) =
      ((finalRows,true),restrict (alphabet finalRows) secondBook) := by
    simp only [tick,Bool.false_eq_true,ite_false,third_stage,small,Bool.or_true]
  have rounds :
      ((tick (background false))^[3] (Refutation.initial (query false))) =
        ((finalRows,true),restrict (alphabet finalRows) secondBook) := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_zero_apply,one,two,three]
  have halted : tick (background false) ((finalRows,true),restrict (alphabet finalRows) secondBook) =
      ((finalRows,true),restrict (alphabet finalRows) secondBook) := rfl
  have enough : 3 ≤ Closure.alphabetCount rows+2 := by decide
  have fuel : Closure.alphabetCount rows+2 = (Closure.alphabetCount rows+2-3)+3 := by omega
  unfold execute
  change (if Closure.shortTest rows = true then rows else
    ((tick (background false))^[Closure.alphabetCount rows+2] (Refutation.initial (query false))).1.1) = finalRows
  simp only [initiallyWide,Bool.false_eq_true,ite_false]
  rw [fuel,Function.iterate_add_apply,rounds,Function.iterate_fixed halted]

theorem extra_edge_stationary :
    stage (background true) (prepare ((background true).2,rows),rows) = rows := by decide +kernel

theorem extra_edge_creates_first_blocker :
    blocked (build (board true)) (lit 1,lit 0) (lit 7) = true ∧
      conflict (build (board true),lit 3,lit 7) = true := by decide +kernel

private theorem forced_false {a : Nat → Bool} {n v : Nat} {b : CNF Nat}
    (base : b.eval a = true) (edge : [(n,false),(v,false)] ∈ b) (on : a n = true) : a v = false := by
  have check := (CNF.eval_eq_true_iff ..).mp base _ edge
  simpa [Clause.eval_cons,Literal.eval,on] using check

theorem stationary_pivot_impossible {a : Nat → Bool} (base : (board true).eval a = true)
    (valid : rows.eval a = true) : a 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro x
  have not4 := forced_false base (v := 4) (by decide) x
  have not5 := forced_false base (v := 5) (by decide) x
  have row1 := (CNF.eval_eq_true_iff ..).mp valid [lit 3,lit 4,lit 5] (by decide)
  have u : a 3 = true := by simpa [Clause.eval_cons,lit,Literal.eval,not4,not5] using row1
  have not6 := forced_false base (v := 6) (by decide) x
  have not7 := forced_false base (v := 7) (by decide) u
  have not8 := forced_false base (v := 8) (by decide) u
  have row2 := (CNF.eval_eq_true_iff ..).mp valid [lit 6,lit 7,lit 8] (by decide)
  simp [Clause.eval_cons,lit,Literal.eval,not6,not7,not8] at row2

def raw (extra : Bool) : CNF Nat := board extra ++ rows
def rawFrame (extra : Bool) : Latent.Frame :=
  Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare (raw extra))))

theorem prior_raw_binary_declines : Refutation.tryClosure (rawFrame false) = none := by
  decide +kernel

theorem new_raw_binary : (tryClosure (rawFrame false)).isSome = true := by decide +kernel

theorem raw_entry : run (raw false) = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp new_raw_binary
  have open_ : (WitnessSplit.prepare (raw false)).1 = false := by decide +kernel
  have first : run (raw false) = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare (raw false))))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  have sat : (raw false).Satisfiable := ⟨fun v => v == 1 || v == 4 || v == 8,by decide⟩
  have yes := (run_exact first).mpr sat
  rwa [yes] at first

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Controls
