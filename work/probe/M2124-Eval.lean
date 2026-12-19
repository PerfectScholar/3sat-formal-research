import ResidualAffineCoverBranchHullControls
import ResidualAffineCoverBranchHullAgenda

open CanonicalResidual
open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineCoverBranchHull (arm report run rounds close advance plan)
open AffineCoverBranchHull.Controls (matched target cube gadget)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- info: (none, none, none) -/
#guard_msgs in
#eval (AffineCoverTwoCuts.ask (matched false),AffineCoverTwoCuts.ask (matched true),AffineCoverTwoCuts.ask cube)

/-- info: (5, 5, true, true, true) -/
#guard_msgs in
#eval let q := matched true
      let lo := arm q 0 false
      let hi := arm q 0 true
      (lo.2.length,hi.2.length,XORSAT.solve lo.1,XORSAT.solve hi.1,
       AffineWidthTwo.implies (report q 0,target 0 true))

def observed (q : AffineCoverLeaf.Query) (k : Nat) : Bool × Option Bool :=
  let snapshot := rounds q k
  ((advance (plan q) snapshot) == snapshot, AffineCoverTwoCuts.ask (snapshot,q.2))

theorem observed_replays (q : AffineCoverLeaf.Query) (k : Nat)
    (within : k ≤ (plan q).1.length+1) (locked : (observed q k).1 = true) :
    run q = (observed q k).2 := by
  have hold : advance (plan q) (rounds q k) = rounds q k := beq_iff_eq.mp locked
  have steps : (plan q).1.length+1 = ((plan q).1.length+1-k)+k := by omega
  have fixed : close q = rounds q k := by
    unfold close rounds
    rw [steps,Function.iterate_add_apply]
    change (advance (plan q))^[(plan q).1.length+1-k] (rounds q k) = rounds q k
    rw [Function.iterate_fixed hold]
  simp only [AffineCoverBranchHull.run,observed,fixed]

/-- info: ((true, some true), (true, some false), true, none) -/
#guard_msgs in
#eval (observed (matched false) 1,observed (matched true) 2,observed cube 0)

/-- info: (3, 3, 0) -/
#guard_msgs in
#eval ((rounds (matched false) 1).length,(rounds (matched true) 1).length,(rounds cube 1).length)

def bridge (before after v : Nat) : AffineCoverLeaf.Denials :=
  [false,true].map fun b => [target before true,AffineClauseLearning.pin (v,b),target after false]

def cascade : AffineCoverLeaf.Query :=
  ([],gadget 0 ++ bridge 0 6 7 ++ bridge 6 12 13)

/-- info: (0, 1, 2, 3, true, some true) -/
#guard_msgs in
#eval ((rounds cascade 0).length,(rounds cascade 1).length,
       (rounds cascade 2).length,(rounds cascade 3).length,observed cascade 3)

def priorWide : AffineDenialHullFeedback.Agenda :=
  ((List.range 5).map fun i => [(i+1,true),(i+1,false)],
    [[⟨[0,1,2,3],false⟩],[⟨[0,1,2,4],false⟩],[⟨[0,1,2,5],false⟩]])

/-- info: (none, some true) -/
#guard_msgs in
#eval (AffinePrivateDenialPair.BranchBanks.finish priorWide,AffinePrivateDenialPair.BranchHullExit.finish priorWide)
